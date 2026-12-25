theorem div_is: !w k q r. w = q * k + r /\ r < k ==> DIV w k = q /\ MOD w k = r
proof
  intro; split
  { apply arith_div "w" "k" "q" "r" >> assumption | simp }
  { apply arith_mod "w" "k" "q" "r" >> assumption | simp }
qed

theorem trip_mov: !d n.
  d < 31 /\ n < 31 ==>
  decode (encode (Mov d n)) = Mov d n
proof
  intro
  obtain "?w. w = encode (Mov d n)" { exists "encode (Mov d n)"; simp }
  have wd "w = encode (Mov d n)" { assumption }
  have we "w = 2852127712 + d + 65536 * n" { rewrite [wd, encode_def]; arith }
  have back "encode (Mov d n) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 1360 /\ MOD (w) 2097152 = 992 + d + 65536 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89128991 + 2048 * n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (89128991 + 2048 * n) 2048 = 43520 + n /\ MOD (89128991 + 2048 * n) 2048 = 31"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 65536 = 43520 + n /\ MOD (w) 65536 = 992 + d"
    { apply div_is { arith } { arith } }
  have v4 "DIV (43520 + n) 32 = 1360 /\ MOD (43520 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4] }
  have own "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, rd, rn] }
  rewrite [decode_def]
  rewrite [n0]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, rd, rn]
qed

theorem trip_addi: !d n i.
  d < 31 /\ n < 31 /\ i < 4096 ==>
  decode (encode (Addi d n i)) = Addi d n i
proof
  intro
  obtain "?w. w = encode (Addi d n i)" { exists "encode (Addi d n i)"; simp }
  have wd "w = encode (Addi d n i)" { assumption }
  have we "w = 2432696320 + d + 32 * n + 1024 * i" { rewrite [wd, encode_def]; arith }
  have back "encode (Addi d n i) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 32 = 76021760 + n + 32 * i /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2375680 + i /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 4194304 = 580 /\ MOD (w) 4194304 = d + 32 * n + 1024 * i"
    { apply div_is { arith } { arith } }
  have v3 "DIV (76021760 + n + 32 * i) 32 = 2375680 + i /\ MOD (76021760 + n + 32 * i) 32 = n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 145 /\ MOD (w) 16777216 = d + 32 * n + 1024 * i"
    { apply div_is { arith } { arith } }
  have v5 "DIV (2375680 + i) 4096 = 580 /\ MOD (2375680 + i) 4096 = i"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have own "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, rd, rn] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, rd, rn]
qed

theorem trip_strx: !t i.
  t < 31 /\ i = 8 * DIV i 8 /\ DIV i 8 < 4096 ==>
  decode (encode (Strx t i)) = Strx t i
proof
  intro
  obtain "?w. w = encode (Strx t i)" { exists "encode (Strx t i)"; simp }
  obtain "?k. k = DIV i 8" { exists "DIV i 8"; simp }
  have kd "i = 8 * k" { arith }
  have kb "k < 4096" { arith }
  clear h2 h5
  have wd "w = encode (Strx t i)" { assumption }
  have we "w = 4177527776 + t + 1024 * k" { rewrite [wd, encode_def, kd]; arith }
  have back "encode (Strx t i) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 32 = 130547743 + 32 * k /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 4079616 + k /\ MOD (w) 1024 = 992 + t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 4194304 = 996 /\ MOD (w) 4194304 = 992 + t + 1024 * k"
    { apply div_is { arith } { arith } }
  have v3 "DIV (130547743 + 32 * k) 32 = 4079616 + k /\ MOD (130547743 + 32 * k) 32 = 31"
    { apply div_is { arith } { arith } }
  have v4 "DIV (4079616 + k) 4096 = 996 /\ MOD (4079616 + k) 4096 = k"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have rt "t = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4] }
  have own "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, rt] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, rt, kd]
qed

theorem trip_movz: !d n.
  d < 31 /\ n < 65536 ==>
  decode (encode (Movz d n)) = Movz d n
proof
  intro
  obtain "?w. w = encode (Movz d n)" { exists "encode (Movz d n)"; simp }
  have wd "w = encode (Movz d n)" { assumption }
  have we "w = 3531603968 + d + 32 * n" { rewrite [wd, encode_def]; arith }
  have back "encode (Movz d n) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 1684 /\ MOD (w) 2097152 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 110362624 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (110362624 + n) 65536 = 1684 /\ MOD (110362624 + n) 65536 = n"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have own "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, rd] }
  rewrite [decode_def]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, rd]
qed

theorem trip_add: !d n m.
  d < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Add d n m)) = Add d n m
proof
  intro
  obtain "?w. w = encode (Add d n m)" { exists "encode (Add d n m)"; simp }
  have wd "w = encode (Add d n m)" { assumption }
  have we "w = 2332033024 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Add d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1112 /\ MOD (w) 2097152 = d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2277376 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (2277376 + 64 * m) 64 = 35584 + m /\ MOD (2277376 + 64 * m) 64 = 0"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 72876032 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v4 "DIV (72876032 + n + 2048 * m) 32 = 2277376 + 64 * m /\ MOD (72876032 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 35584 + m /\ MOD (w) 65536 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (35584 + m) 32 = 1112 /\ MOD (35584 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rd, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rd, rn, rm]
qed

theorem trip_sub: !d n m.
  d < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Sub d n m)) = Sub d n m
proof
  intro
  obtain "?w. w = encode (Sub d n m)" { exists "encode (Sub d n m)"; simp }
  have wd "w = encode (Sub d n m)" { assumption }
  have we "w = 3405774848 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Sub d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1624 /\ MOD (w) 2097152 = d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 3325952 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (3325952 + 64 * m) 64 = 51968 + m /\ MOD (3325952 + 64 * m) 64 = 0"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 106430464 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v4 "DIV (106430464 + n + 2048 * m) 32 = 3325952 + 64 * m /\ MOD (106430464 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 51968 + m /\ MOD (w) 65536 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (51968 + m) 32 = 1624 /\ MOD (51968 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rd, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rd, rn, rm]
qed

theorem trip_udiv: !d n m.
  d < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Udiv d n m)) = Udiv d n m
proof
  intro
  obtain "?w. w = encode (Udiv d n m)" { exists "encode (Udiv d n m)"; simp }
  have wd "w = encode (Udiv d n m)" { assumption }
  have we "w = 2596276224 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Udiv d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1238 /\ MOD (w) 2097152 = 2048 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2535426 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (2535426 + 64 * m) 64 = 39616 + m /\ MOD (2535426 + 64 * m) 64 = 2"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81133632 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v4 "DIV (81133632 + n + 2048 * m) 32 = 2535426 + 64 * m /\ MOD (81133632 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 39616 + m /\ MOD (w) 65536 = 2048 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (39616 + m) 32 = 1238 /\ MOD (39616 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rd, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rd, rn, rm]
qed

theorem trip_andx: !d n m.
  d < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Andx d n m)) = Andx d n m
proof
  intro
  obtain "?w. w = encode (Andx d n m)" { exists "encode (Andx d n m)"; simp }
  have wd "w = encode (Andx d n m)" { assumption }
  have we "w = 2315255808 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Andx d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1104 /\ MOD (w) 2097152 = d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2260992 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (2260992 + 64 * m) 64 = 35328 + m /\ MOD (2260992 + 64 * m) 64 = 0"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 72351744 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v4 "DIV (72351744 + n + 2048 * m) 32 = 2260992 + 64 * m /\ MOD (72351744 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 35328 + m /\ MOD (w) 65536 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (35328 + m) 32 = 1104 /\ MOD (35328 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rd, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rd, rn, rm]
qed

theorem trip_orr: !d n m.
  d < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Orr d n m)) = Orr d n m
proof
  intro
  obtain "?w. w = encode (Orr d n m)" { exists "encode (Orr d n m)"; simp }
  have wd "w = encode (Orr d n m)" { assumption }
  have we "w = 2852126720 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Orr d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1360 /\ MOD (w) 2097152 = d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 89128960 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (89128960 + n + 2048 * m) 2048 = 43520 + m /\ MOD (89128960 + n + 2048 * m) 2048 = n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 1024 = 2785280 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (2785280 + 64 * m) 64 = 43520 + m /\ MOD (2785280 + 64 * m) 64 = 0"
    { apply div_is { arith } { arith } }
  have v5 "DIV (89128960 + n + 2048 * m) 32 = 2785280 + 64 * m /\ MOD (89128960 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (w) 65536 = 43520 + m /\ MOD (w) 65536 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (43520 + m) 32 = 1360 /\ MOD (43520 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7]; arith }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7] }
  have own "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, rd, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, rd, rn, rm]
qed

theorem trip_eor: !d n m.
  d < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Eor d n m)) = Eor d n m
proof
  intro
  obtain "?w. w = encode (Eor d n m)" { exists "encode (Eor d n m)"; simp }
  have wd "w = encode (Eor d n m)" { assumption }
  have we "w = 3388997632 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Eor d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1616 /\ MOD (w) 2097152 = d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 3309568 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (3309568 + 64 * m) 64 = 51712 + m /\ MOD (3309568 + 64 * m) 64 = 0"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 105906176 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v4 "DIV (105906176 + n + 2048 * m) 32 = 3309568 + 64 * m /\ MOD (105906176 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 51712 + m /\ MOD (w) 65536 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (51712 + m) 32 = 1616 /\ MOD (51712 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rd, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rd, rn, rm]
qed

theorem trip_mul: !d n m.
  d < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Mul d n m)) = Mul d n m
proof
  intro
  obtain "?w. w = encode (Mul d n m)" { exists "encode (Mul d n m)"; simp }
  have wd "w = encode (Mul d n m)" { assumption }
  have we "w = 2600500224 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Mul d n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1240 /\ MOD (w) 2097152 = 31744 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2539551 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (2539551 + 64 * m) 64 = 39680 + m /\ MOD (2539551 + 64 * m) 64 = 31"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 81265632 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v4 "DIV (81265632 + n + 2048 * m) 32 = 2539551 + 64 * m /\ MOD (81265632 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 39680 + m /\ MOD (w) 65536 = 31744 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (39680 + m) 32 = 1240 /\ MOD (39680 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rd, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rd, rn, rm]
qed

theorem trip_lsr8: !d n.
  d < 31 /\ n < 31 ==>
  decode (encode (Lsr8 d n)) = Lsr8 d n
proof
  intro
  obtain "?w. w = encode (Lsr8 d n)" { exists "encode (Lsr8 d n)"; simp }
  have wd "w = encode (Lsr8 d n)" { assumption }
  have we "w = 3544775680 + d + 32 * n" { rewrite [wd, encode_def]; arith }
  have back "encode (Lsr8 d n) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 1690 /\ MOD (w) 2097152 = 588800 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 110774240 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3461695 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (110774240 + n) 32 = 3461695 /\ MOD (110774240 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3]; arith }
  have own "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> T" { simp [v0, v1, v2, v3, rd, rn] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, rd, rn]
qed

theorem trip_cmp: !n m.
  n < 31 /\ m < 31 ==>
  decode (encode (Cmp n m)) = Cmp n m
proof
  intro
  obtain "?w. w = encode (Cmp n m)" { exists "encode (Cmp n m)"; simp }
  have wd "w = encode (Cmp n m)" { assumption }
  have we "w = 3942645791 + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Cmp n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 1880 /\ MOD (w) 2097152 = 31 + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 3850240 + 64 * m /\ MOD (w) 1024 = 31 + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (3850240 + 64 * m) 64 = 60160 + m /\ MOD (3850240 + 64 * m) 64 = 0"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 32 = 123207680 + n + 2048 * m /\ MOD (w) 32 = 31"
    { apply div_is { arith } { arith } }
  have v4 "DIV (123207680 + n + 2048 * m) 32 = 3850240 + 64 * m /\ MOD (123207680 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 60160 + m /\ MOD (w) 65536 = 31 + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (60160 + m) 32 = 1880 /\ MOD (60160 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rn, rm]
qed

theorem trip_cseteq: !d.
  d < 31 ==>
  decode (encode (CsetEq d)) = CsetEq d
proof
  intro
  obtain "?w. w = encode (CsetEq d)" { exists "encode (CsetEq d)"; simp }
  have wd "w = encode (CsetEq d)" { assumption }
  have we "w = 2594117600 + d" { rewrite [wd, encode_def]; arith }
  have back "encode (CsetEq d) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 2097152 = 1236 /\ MOD (w) 2097152 = 2037728 + d"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81066175 /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have own "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, rd] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, rd]
qed

theorem trip_csetlo: !d.
  d < 31 ==>
  decode (encode (CsetLo d)) = CsetLo d
proof
  intro
  obtain "?w. w = encode (CsetLo d)" { exists "encode (CsetLo d)"; simp }
  have wd "w = encode (CsetLo d)" { assumption }
  have we "w = 2594121696 + d" { rewrite [wd, encode_def]; arith }
  have back "encode (CsetLo d) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 2097152 = 1236 /\ MOD (w) 2097152 = 2041824 + d"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 81066303 /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1] }
  have own "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, rd] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, rd]
qed

theorem trip_ldrb: !t n m.
  t < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Ldrb t n m)) = Ldrb t n m
proof
  intro
  obtain "?w. w = encode (Ldrb t n m)" { exists "encode (Ldrb t n m)"; simp }
  have wd "w = encode (Ldrb t n m)" { assumption }
  have we "w = 945842176 + t + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Ldrb t n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 451 /\ MOD (w) 2097152 = 26624 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29557568 + n + 2048 * m /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 923674 + 64 * m /\ MOD (w) 1024 = t + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (923674 + 64 * m) 64 = 14432 + m /\ MOD (923674 + 64 * m) 64 = 26"
    { apply div_is { arith } { arith } }
  have v4 "DIV (29557568 + n + 2048 * m) 32 = 923674 + 64 * m /\ MOD (29557568 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 14432 + m /\ MOD (w) 65536 = 26624 + t + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (14432 + m) 32 = 451 /\ MOD (14432 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rt "t = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have own "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rt, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rt, rn, rm]
qed

theorem trip_strb: !t n m.
  t < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Strb t n m)) = Strb t n m
proof
  intro
  obtain "?w. w = encode (Strb t n m)" { exists "encode (Strb t n m)"; simp }
  have wd "w = encode (Strb t n m)" { assumption }
  have we "w = 941647872 + t + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Strb t n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 449 /\ MOD (w) 2097152 = 26624 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 29426496 + n + 2048 * m /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 919578 + 64 * m /\ MOD (w) 1024 = t + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (919578 + 64 * m) 64 = 14368 + m /\ MOD (919578 + 64 * m) 64 = 26"
    { apply div_is { arith } { arith } }
  have v4 "DIV (29426496 + n + 2048 * m) 32 = 919578 + 64 * m /\ MOD (29426496 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 14368 + m /\ MOD (w) 65536 = 26624 + t + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (14368 + m) 32 = 449 /\ MOD (14368 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rt "t = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rt, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rt, rn, rm]
qed

theorem trip_ldrq: !t n m.
  t < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Ldrq t n m)) = Ldrq t n m
proof
  intro
  obtain "?w. w = encode (Ldrq t n m)" { exists "encode (Ldrq t n m)"; simp }
  have wd "w = encode (Ldrq t n m)" { assumption }
  have we "w = 4167071744 + t + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Ldrq t n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1987 /\ MOD (w) 2097152 = 30720 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130220992 + n + 2048 * m /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4069406 + 64 * m /\ MOD (w) 1024 = t + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (4069406 + 64 * m) 64 = 63584 + m /\ MOD (4069406 + 64 * m) 64 = 30"
    { apply div_is { arith } { arith } }
  have v4 "DIV (130220992 + n + 2048 * m) 32 = 4069406 + 64 * m /\ MOD (130220992 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 63584 + m /\ MOD (w) 65536 = 30720 + t + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (63584 + m) 32 = 1987 /\ MOD (63584 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rt "t = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rt, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rt, rn, rm]
qed

theorem trip_strq: !t n m.
  t < 31 /\ n < 31 /\ m < 31 ==>
  decode (encode (Strq t n m)) = Strq t n m
proof
  intro
  obtain "?w. w = encode (Strq t n m)" { exists "encode (Strq t n m)"; simp }
  have wd "w = encode (Strq t n m)" { assumption }
  have we "w = 4162877440 + t + 32 * n + 65536 * m" { rewrite [wd, encode_def]; arith }
  have back "encode (Strq t n m) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1985 /\ MOD (w) 2097152 = 30720 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 130089920 + n + 2048 * m /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4065310 + 64 * m /\ MOD (w) 1024 = t + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (4065310 + 64 * m) 64 = 63520 + m /\ MOD (4065310 + 64 * m) 64 = 30"
    { apply div_is { arith } { arith } }
  have v4 "DIV (130089920 + n + 2048 * m) 32 = 4065310 + 64 * m /\ MOD (130089920 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 65536 = 63520 + m /\ MOD (w) 65536 = 30720 + t + 32 * n"
    { apply div_is { arith } { arith } }
  have v6 "DIV (63520 + m) 32 = 1985 /\ MOD (63520 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rt "t = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, rt, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, rt, rn, rm]
qed

theorem trip_subi: !d n i.
  d < 31 /\ n < 31 /\ i < 4096 ==>
  decode (encode (Subi d n i)) = Subi d n i
proof
  intro
  obtain "?w. w = encode (Subi d n i)" { exists "encode (Subi d n i)"; simp }
  have wd "w = encode (Subi d n i)" { assumption }
  have we "w = 3506438144 + d + 32 * n + 1024 * i" { rewrite [wd, encode_def]; arith }
  have back "encode (Subi d n i) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 32 = 109576192 + n + 32 * i /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 3424256 + i /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 4194304 = 836 /\ MOD (w) 4194304 = d + 32 * n + 1024 * i"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 16777216 = 209 /\ MOD (w) 16777216 = d + 32 * n + 1024 * i"
    { apply div_is { arith } { arith } }
  have v4 "DIV (109576192 + n + 32 * i) 32 = 3424256 + i /\ MOD (109576192 + n + 32 * i) 32 = n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (3424256 + i) 4096 = 836 /\ MOD (3424256 + i) 4096 = i"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have own "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, rd, rn] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, rd, rn]
qed

theorem trip_subsp: !i.
  i < 4096 ==>
  decode (encode (Subsp i)) = Subsp i
proof
  intro
  obtain "?w. w = encode (Subsp i)" { exists "encode (Subsp i)"; simp }
  have wd "w = encode (Subsp i)" { assumption }
  have we "w = 3506439167 + 1024 * i" { rewrite [wd, encode_def]; arith }
  have back "encode (Subsp i) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 32 = 109576223 + 32 * i /\ MOD (w) 32 = 31"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 3424256 + i /\ MOD (w) 1024 = 1023"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 4194304 = 836 /\ MOD (w) 4194304 = 1023 + 1024 * i"
    { apply div_is { arith } { arith } }
  have v3 "DIV (3424256 + i) 4096 = 836 /\ MOD (3424256 + i) 4096 = i"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3]; arith }
  have own "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> T" { simp [v0, v1, v2, v3] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3]
qed

theorem trip_addsp: !i.
  i < 4096 ==>
  decode (encode (Addsp i)) = Addsp i
proof
  intro
  obtain "?w. w = encode (Addsp i)" { exists "encode (Addsp i)"; simp }
  have wd "w = encode (Addsp i)" { assumption }
  have we "w = 2432697343 + 1024 * i" { rewrite [wd, encode_def]; arith }
  have back "encode (Addsp i) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 32 = 76021791 + 32 * i /\ MOD (w) 32 = 31"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2375680 + i /\ MOD (w) 1024 = 1023"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 4194304 = 580 /\ MOD (w) 4194304 = 1023 + 1024 * i"
    { apply div_is { arith } { arith } }
  have v3 "DIV (2375680 + i) 4096 = 580 /\ MOD (2375680 + i) 4096 = i"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3] }
  have own "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> T" { simp [v0, v1, v2, v3] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3]
qed

theorem trip_spadd: !d i.
  d < 31 /\ i < 4096 ==>
  decode (encode (Spadd d i)) = Spadd d i
proof
  intro
  obtain "?w. w = encode (Spadd d i)" { exists "encode (Spadd d i)"; simp }
  have wd "w = encode (Spadd d i)" { assumption }
  have we "w = 2432697312 + d + 1024 * i" { rewrite [wd, encode_def]; arith }
  have back "encode (Spadd d i) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 32 = 76021791 + 32 * i /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 2375680 + i /\ MOD (w) 1024 = 992 + d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 4194304 = 580 /\ MOD (w) 4194304 = 992 + d + 1024 * i"
    { apply div_is { arith } { arith } }
  have v3 "DIV (76021791 + 32 * i) 32 = 2375680 + i /\ MOD (76021791 + 32 * i) 32 = 31"
    { apply div_is { arith } { arith } }
  have v4 "DIV (2375680 + i) 4096 = 580 /\ MOD (2375680 + i) 4096 = i"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have own "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, rd] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, rd]
qed

theorem trip_blr: !n.
  n < 31 ==>
  decode (encode (Blr n)) = Blr n
proof
  intro
  obtain "?w. w = encode (Blr n)" { exists "encode (Blr n)"; simp }
  have wd "w = encode (Blr n)" { assumption }
  have we "w = 3594452992 + 32 * n" { rewrite [wd, encode_def]; arith }
  have back "encode (Blr n) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 2097152 = 1713 /\ MOD (w) 2097152 = 2031616 + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 112326656 + n /\ MOD (w) 32 = 0"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3510208 /\ MOD (w) 1024 = 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 856 /\ MOD (w) 4194304 = 4128768 + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 214 /\ MOD (w) 16777216 = 4128768 + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (112326656 + n) 32 = 3510208 /\ MOD (112326656 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have own "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, rn] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, rn]
qed

theorem trip_ret: decode (encode (Ret)) = Ret
proof
  intro
  obtain "?w. w = encode (Ret)" { exists "encode (Ret)"; simp }
  have wd "w = encode (Ret)" { assumption }
  have we "w = 3596551104" { rewrite [wd, encode_def]; arith }
  have back "encode (Ret) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h1
  have v0 "DIV (w) 2097152 = 1714 /\ MOD (w) 2097152 = 2032576"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 112392222 /\ MOD (w) 32 = 0"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3512256 /\ MOD (w) 1024 = 960"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 857 /\ MOD (w) 4194304 = 2032576"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 214 /\ MOD (w) 16777216 = 6226880"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 67108864 = 53 /\ MOD (w) 67108864 = 39781312"
    { apply div_is { arith } { arith } }
  have own "w = 3596551104 <=> T" { simp [we] }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n50 "DIV w 1024 = 246561 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n51 "DIV w 16777216 = 180 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n52 "DIV w 67108864 = 5 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5]
qed

theorem trip_vceq: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vector (Vceq d n m))) = Vector (Vceq d n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vceq d n m))" { exists "encode (Vector (Vceq d n m))"; simp }
  have wd "w = encode (Vector (Vceq d n m))" { assumption }
  have we "w = 1847626752 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vceq d n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 881 /\ MOD (w) 2097152 = 35840 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 57738336 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1804323 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 440 /\ MOD (w) 4194304 = 2132992 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 110 /\ MOD (w) 16777216 = 2132992 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1804323 + 64 * m) 64 = 28192 + m /\ MOD (1804323 + 64 * m) 64 = 35"
    { apply div_is { arith } { arith } }
  have v6 "DIV (57738336 + n + 2048 * m) 32 = 1804323 + 64 * m /\ MOD (57738336 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 28192 + m /\ MOD (w) 65536 = 35840 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (28192 + m) 32 = 881 /\ MOD (28192 + m) 32 = m"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vmin: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vector (Vmin d n m))) = Vector (Vmin d n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vmin d n m))" { exists "encode (Vector (Vmin d n m))"; simp }
  have wd "w = encode (Vector (Vmin d n m))" { assumption }
  have we "w = 1847618560 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vmin d n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 881 /\ MOD (w) 2097152 = 27648 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 57738080 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1804315 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 440 /\ MOD (w) 4194304 = 2124800 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 110 /\ MOD (w) 16777216 = 2124800 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1804315 + 64 * m) 64 = 28192 + m /\ MOD (1804315 + 64 * m) 64 = 27"
    { apply div_is { arith } { arith } }
  have v6 "DIV (57738080 + n + 2048 * m) 32 = 1804315 + 64 * m /\ MOD (57738080 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 28192 + m /\ MOD (w) 65536 = 27648 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (28192 + m) 32 = 881 /\ MOD (28192 + m) 32 = m"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vminv: !d n.
  d < 32 /\ n < 32 ==>
  decode (encode (Vector (Vminv d n))) = Vector (Vminv d n)
proof
  intro
  obtain "?w. w = encode (Vector (Vminv d n))" { exists "encode (Vector (Vminv d n))"; simp }
  have wd "w = encode (Vector (Vminv d n))" { assumption }
  have we "w = 1848748032 + d + 32 * n" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vminv d n)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 881 /\ MOD (w) 2097152 = 1157120 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 57773376 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1805418 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 440 /\ MOD (w) 4194304 = 3254272 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 110 /\ MOD (w) 16777216 = 3254272 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1805418) 64 = 28209 /\ MOD (1805418) 64 = 42"
    { apply div_is { arith } { arith } }
  have v6 "DIV (57773376 + n) 32 = 1805418 /\ MOD (57773376 + n) 32 = n"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6] }
  have own "DIV w 1024 = 1805418 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6]
qed

theorem trip_vmov: !d n.
  d < 31 /\ n < 32 ==>
  decode (encode (Vector (Vmov d n))) = Vector (Vmov d n)
proof
  intro
  obtain "?w. w = encode (Vector (Vmov d n))" { exists "encode (Vector (Vmov d n))"; simp }
  have wd "w = encode (Vector (Vmov d n))" { assumption }
  have we "w = 234961920 + d + 32 * n" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vmov d n)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 112 /\ MOD (w) 2097152 = 80896 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 7342560 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 229455 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 56 /\ MOD (w) 4194304 = 80896 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 14 /\ MOD (w) 16777216 = 80896 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (7342560 + n) 32 = 229455 /\ MOD (7342560 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have own "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, rd] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, rd]
qed

theorem trip_vfadd: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vector (Vfadd d n m))) = Vector (Vfadd d n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vfadd d n m))" { exists "encode (Vector (Vfadd d n m))"; simp }
  have wd "w = encode (Vector (Vfadd d n m))" { assumption }
  have we "w = 509618176 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vfadd d n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 243 /\ MOD (w) 2097152 = 10240 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 15925568 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 497674 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 121 /\ MOD (w) 4194304 = 2107392 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 30 /\ MOD (w) 16777216 = 6301696 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (497674 + 64 * m) 64 = 7776 + m /\ MOD (497674 + 64 * m) 64 = 10"
    { apply div_is { arith } { arith } }
  have v6 "DIV (15925568 + n + 2048 * m) 32 = 497674 + 64 * m /\ MOD (15925568 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 7776 + m /\ MOD (w) 65536 = 10240 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (7776 + m) 32 = 243 /\ MOD (7776 + m) 32 = m"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have own "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vfmul: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vector (Vfmul d n m))) = Vector (Vfmul d n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vfmul d n m))" { exists "encode (Vector (Vfmul d n m))"; simp }
  have wd "w = encode (Vector (Vfmul d n m))" { assumption }
  have we "w = 509609984 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vfmul d n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 243 /\ MOD (w) 2097152 = 2048 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 15925312 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 497666 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 121 /\ MOD (w) 4194304 = 2099200 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 30 /\ MOD (w) 16777216 = 6293504 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (497666 + 64 * m) 64 = 7776 + m /\ MOD (497666 + 64 * m) 64 = 2"
    { apply div_is { arith } { arith } }
  have v6 "DIV (15925312 + n + 2048 * m) 32 = 497666 + 64 * m /\ MOD (15925312 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 7776 + m /\ MOD (w) 65536 = 2048 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (7776 + m) 32 = 243 /\ MOD (7776 + m) 32 = m"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vfmovd: !d n.
  d < 32 /\ n < 31 ==>
  decode (encode (Vector (Vfmovd d n))) = Vector (Vfmovd d n)
proof
  intro
  obtain "?w. w = encode (Vector (Vfmovd d n))" { exists "encode (Vector (Vfmovd d n))"; simp }
  have wd "w = encode (Vector (Vfmovd d n))" { assumption }
  have we "w = 2657550336 + d + 32 * n" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vfmovd d n)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 1267 /\ MOD (w) 2097152 = 458752 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 83048448 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2595264 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 633 /\ MOD (w) 4194304 = 2555904 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 158 /\ MOD (w) 16777216 = 6750208 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (83048448 + n) 32 = 2595264 /\ MOD (83048448 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have own "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, rn] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, rn]
qed

theorem trip_vfmovx: !d n.
  d < 31 /\ n < 32 ==>
  decode (encode (Vector (Vfmovx d n))) = Vector (Vfmovx d n)
proof
  intro
  obtain "?w. w = encode (Vector (Vfmovx d n))" { exists "encode (Vector (Vfmovx d n))"; simp }
  have wd "w = encode (Vector (Vfmovx d n))" { assumption }
  have we "w = 2657484800 + d + 32 * n" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vfmovx d n)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 1267 /\ MOD (w) 2097152 = 393216 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 83046400 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 2595200 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 633 /\ MOD (w) 4194304 = 2490368 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 158 /\ MOD (w) 16777216 = 6684672 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (83046400 + n) 32 = 2595200 /\ MOD (83046400 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have own "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, rd] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, rd]
qed

theorem trip_vadd4: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vector (Vadd4 d n m))) = Vector (Vadd4 d n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vadd4 d n m))" { exists "encode (Vector (Vadd4 d n m))"; simp }
  have wd "w = encode (Vector (Vadd4 d n m))" { assumption }
  have we "w = 1319142400 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vadd4 d n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 629 /\ MOD (w) 2097152 = 33792 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 41223200 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1288225 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 314 /\ MOD (w) 4194304 = 2130944 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 78 /\ MOD (w) 16777216 = 10519552 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1288225 + 64 * m) 64 = 20128 + m /\ MOD (1288225 + 64 * m) 64 = 33"
    { apply div_is { arith } { arith } }
  have v6 "DIV (41223200 + n + 2048 * m) 32 = 1288225 + 64 * m /\ MOD (41223200 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 20128 + m /\ MOD (w) 65536 = 33792 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (20128 + m) 32 = 629 /\ MOD (20128 + m) 32 = m"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_veor: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vector (Veor d n m))) = Vector (Veor d n m)
proof
  intro
  obtain "?w. w = encode (Vector (Veor d n m))" { exists "encode (Vector (Veor d n m))"; simp }
  have wd "w = encode (Vector (Veor d n m))" { assumption }
  have we "w = 1847598080 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Veor d n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 881 /\ MOD (w) 2097152 = 7168 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 57737440 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1804295 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 440 /\ MOD (w) 4194304 = 2104320 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 110 /\ MOD (w) 16777216 = 2104320 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1804295 + 64 * m) 64 = 28192 + m /\ MOD (1804295 + 64 * m) 64 = 7"
    { apply div_is { arith } { arith } }
  have v6 "DIV (57737440 + n + 2048 * m) 32 = 1804295 + 64 * m /\ MOD (57737440 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 28192 + m /\ MOD (w) 65536 = 7168 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (28192 + m) 32 = 881 /\ MOD (28192 + m) 32 = m"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vshl4: !d n k.
  d < 32 /\ n < 32 /\ k < 32 ==>
  decode (encode (Vector (Vshl4 d n k))) = Vector (Vshl4 d n k)
proof
  intro
  obtain "?w. w = encode (Vector (Vshl4 d n k))" { exists "encode (Vector (Vshl4 d n k))"; simp }
  have wd "w = encode (Vector (Vshl4 d n k))" { assumption }
  have we "w = 1327518720 + d + 32 * n + 65536 * k" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vshl4 d n k)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 633 /\ MOD (w) 2097152 = 21504 + d + 32 * n + 65536 * k"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 41484960 + n + 2048 * k /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1296405 + 64 * k /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 316 /\ MOD (w) 4194304 = 2118656 + d + 32 * n + 65536 * k"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 79 /\ MOD (w) 16777216 = 2118656 + d + 32 * n + 65536 * k"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1296405 + 64 * k) 64 = 20256 + k /\ MOD (1296405 + 64 * k) 64 = 21"
    { apply div_is { arith } { arith } }
  have v6 "DIV (41484960 + n + 2048 * k) 32 = 1296405 + 64 * k /\ MOD (41484960 + n + 2048 * k) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 20256 + k /\ MOD (w) 65536 = 21504 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (20256 + k) 32 = 633 /\ MOD (20256 + k) 32 = k"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vsri4: !d n k.
  d < 32 /\ n < 32 /\ k < 32 ==>
  decode (encode (Vector (Vsri4 d n k))) = Vector (Vsri4 d n k)
proof
  intro
  obtain "?w. w = encode (Vector (Vsri4 d n k))" { exists "encode (Vector (Vsri4 d n k))"; simp }
  have wd "w = encode (Vector (Vsri4 d n k))" { assumption }
  have we "w = 1864385536 + d + 32 * n + 65536 * k" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vsri4 d n k)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 889 /\ MOD (w) 2097152 = 17408 + d + 32 * n + 65536 * k"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 58262048 + n + 2048 * k /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1820689 + 64 * k /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 444 /\ MOD (w) 4194304 = 2114560 + d + 32 * n + 65536 * k"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 111 /\ MOD (w) 16777216 = 2114560 + d + 32 * n + 65536 * k"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1820689 + 64 * k) 64 = 28448 + k /\ MOD (1820689 + 64 * k) 64 = 17"
    { apply div_is { arith } { arith } }
  have v6 "DIV (58262048 + n + 2048 * k) 32 = 1820689 + 64 * k /\ MOD (58262048 + n + 2048 * k) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 28448 + k /\ MOD (w) 65536 = 17408 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (28448 + k) 32 = 889 /\ MOD (28448 + k) 32 = k"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vext: !d n m k.
  d < 32 /\ n < 32 /\ m < 32 /\ k < 16 ==>
  decode (encode (Vector (Vext d n m k))) = Vector (Vext d n m k)
proof
  intro
  obtain "?w. w = encode (Vector (Vext d n m k))" { exists "encode (Vector (Vext d n m k))"; simp }
  have wd "w = encode (Vector (Vext d n m k))" { assumption }
  have we "w = 1845493760 + d + 32 * n + 65536 * m + 2048 * k" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vext d n m k)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h5
  have v0 "DIV (w) 2097152 = 880 /\ MOD (w) 2097152 = d + 32 * n + 65536 * m + 2048 * k"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 57671680 + n + 2048 * m + 64 * k /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1802240 + 64 * m + 2 * k /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 440 /\ MOD (w) 4194304 = d + 32 * n + 65536 * m + 2048 * k"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 110 /\ MOD (w) 16777216 = d + 32 * n + 65536 * m + 2048 * k"
    { apply div_is { arith } { arith } }
  have v5 "DIV (w) 32768 = 56320 + 2 * m /\ MOD (w) 32768 = d + 32 * n + 2048 * k"
    { apply div_is { arith } { arith } }
  have v6 "DIV (56320 + 2 * m) 2 = 28160 + m /\ MOD (56320 + 2 * m) 2 = 0"
    { apply div_is { arith } { arith } }
  have v7 "DIV (1802240 + 64 * m + 2 * k) 2 = 901120 + 32 * m + k /\ MOD (1802240 + 64 * m + 2 * k) 2 = 0"
    { apply div_is { arith } { arith } }
  have v8 "DIV (57671680 + n + 2048 * m + 64 * k) 32 = 1802240 + 64 * m + 2 * k /\ MOD (57671680 + n + 2048 * m + 64 * k) 32 = n"
    { apply div_is { arith } { arith } }
  have v9 "DIV (w) 65536 = 28160 + m /\ MOD (w) 65536 = d + 32 * n + 2048 * k"
    { apply div_is { arith } { arith } }
  have v10 "DIV (28160 + m) 32 = 880 /\ MOD (28160 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have v11 "DIV (w) 2048 = 901120 + 32 * m + k /\ MOD (w) 2048 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v12 "DIV (901120 + 32 * m + k) 16 = 56320 + 2 * m /\ MOD (901120 + 32 * m + k) 16 = k"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  have own "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
qed

theorem trip_vinsh: !d n.
  d < 32 /\ n < 31 ==>
  decode (encode (Vector (Vinsh d n))) = Vector (Vinsh d n)
proof
  intro
  obtain "?w. w = encode (Vector (Vinsh d n))" { exists "encode (Vector (Vinsh d n))"; simp }
  have wd "w = encode (Vector (Vinsh d n))" { assumption }
  have we "w = 1310202880 + d + 32 * n" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vinsh d n)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 624 /\ MOD (w) 2097152 = 1580032 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 40943840 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1279495 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 312 /\ MOD (w) 4194304 = 1580032 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 78 /\ MOD (w) 16777216 = 1580032 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (40943840 + n) 32 = 1279495 /\ MOD (40943840 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have own "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, rn] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, rn]
qed

theorem trip_vmovh: !d n.
  d < 31 /\ n < 32 ==>
  decode (encode (Vector (Vmovh d n))) = Vector (Vmovh d n)
proof
  intro
  obtain "?w. w = encode (Vector (Vmovh d n))" { exists "encode (Vector (Vmovh d n))"; simp }
  have wd "w = encode (Vector (Vmovh d n))" { assumption }
  have we "w = 1310211072 + d + 32 * n" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vmovh d n)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 624 /\ MOD (w) 2097152 = 1588224 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 40944096 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1279503 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 312 /\ MOD (w) 4194304 = 1588224 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 78 /\ MOD (w) 16777216 = 1588224 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (40944096 + n) 32 = 1279503 /\ MOD (40944096 + n) 32 = n"
    { apply div_is { arith } { arith } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have own "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, rd] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, rd]
qed

theorem trip_vand: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vector (Vand d n m))) = Vector (Vand d n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vand d n m))" { exists "encode (Vector (Vand d n m))"; simp }
  have wd "w = encode (Vector (Vand d n m))" { assumption }
  have we "w = 1310727168 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vand d n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 625 /\ MOD (w) 2097152 = 7168 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 40960224 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1280007 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 312 /\ MOD (w) 4194304 = 2104320 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 78 /\ MOD (w) 16777216 = 2104320 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1280007 + 64 * m) 64 = 20000 + m /\ MOD (1280007 + 64 * m) 64 = 7"
    { apply div_is { arith } { arith } }
  have v6 "DIV (40960224 + n + 2048 * m) 32 = 1280007 + 64 * m /\ MOD (40960224 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 20000 + m /\ MOD (w) 65536 = 7168 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (20000 + m) 32 = 625 /\ MOD (20000 + m) 32 = m"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have own "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vhi: !d n m.
  d < 32 /\ n < 32 /\ m < 32 ==>
  decode (encode (Vector (Vhi d n m))) = Vector (Vhi d n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vhi d n m))" { exists "encode (Vector (Vhi d n m))"; simp }
  have wd "w = encode (Vector (Vhi d n m))" { assumption }
  have we "w = 1847604224 + d + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vhi d n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 881 /\ MOD (w) 2097152 = 13312 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 57737632 + n + 2048 * m /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 1804301 + 64 * m /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 440 /\ MOD (w) 4194304 = 2110464 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 110 /\ MOD (w) 16777216 = 2110464 + d + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (1804301 + 64 * m) 64 = 28192 + m /\ MOD (1804301 + 64 * m) 64 = 13"
    { apply div_is { arith } { arith } }
  have v6 "DIV (57737632 + n + 2048 * m) 32 = 1804301 + 64 * m /\ MOD (57737632 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 28192 + m /\ MOD (w) 65536 = 13312 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (28192 + m) 32 = 881 /\ MOD (28192 + m) 32 = m"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8]
qed

theorem trip_vshrn: !d n.
  d < 32 /\ n < 32 ==>
  decode (encode (Vector (Vshrn d n))) = Vector (Vshrn d n)
proof
  intro
  obtain "?w. w = encode (Vector (Vshrn d n))" { exists "encode (Vector (Vshrn d n))"; simp }
  have wd "w = encode (Vector (Vshrn d n))" { assumption }
  have we "w = 252478464 + d + 32 * n" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vshrn d n)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 2097152 = 120 /\ MOD (w) 2097152 = 820224 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 7889952 + n /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 246561 /\ MOD (w) 1024 = d + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 60 /\ MOD (w) 4194304 = 820224 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 15 /\ MOD (w) 16777216 = 820224 + d + 32 * n"
    { apply div_is { arith } { arith } }
  have v5 "DIV (7889952 + n) 32 = 246561 /\ MOD (7889952 + n) 32 = n"
    { apply div_is { arith } { arith } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n40 "DIV w 1024 = 1805418 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { simp [v0, v1, v2, v3, v4, v5] }
  have own "DIV w 1024 = 246561 <=> T" { simp [v0, v1, v2, v3, v4, v5] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5]
qed

theorem trip_vldr1: !t n m.
  t < 32 /\ n < 31 /\ m < 31 ==>
  decode (encode (Vector (Vldr 1 t n m))) = Vector (Vldr 1 t n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vldr 1 t n m))" { exists "encode (Vector (Vldr 1 t n m))"; simp }
  have wd "w = encode (Vector (Vldr 1 t n m))" { assumption }
  have we "w = 1012951040 + t + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vldr 1 t n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 483 /\ MOD (w) 2097152 = 26624 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 31654720 + n + 2048 * m /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 989210 + 64 * m /\ MOD (w) 1024 = t + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 241 /\ MOD (w) 4194304 = 2123776 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 60 /\ MOD (w) 16777216 = 6318080 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (989210 + 64 * m) 64 = 15456 + m /\ MOD (989210 + 64 * m) 64 = 26"
    { apply div_is { arith } { arith } }
  have v6 "DIV (31654720 + n + 2048 * m) 32 = 989210 + 64 * m /\ MOD (31654720 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 15456 + m /\ MOD (w) 65536 = 26624 + t + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (15456 + m) 32 = 483 /\ MOD (15456 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, rn, rm]
qed

theorem trip_vldr4: !t n m.
  t < 32 /\ n < 31 /\ m < 31 ==>
  decode (encode (Vector (Vldr 4 t n m))) = Vector (Vldr 4 t n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vldr 4 t n m))" { exists "encode (Vector (Vldr 4 t n m))"; simp }
  have wd "w = encode (Vector (Vldr 4 t n m))" { assumption }
  have we "w = 3160434688 + t + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vldr 4 t n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 1507 /\ MOD (w) 2097152 = 26624 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 98763584 + n + 2048 * m /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 3086362 + 64 * m /\ MOD (w) 1024 = t + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 753 /\ MOD (w) 4194304 = 2123776 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 188 /\ MOD (w) 16777216 = 6318080 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (3086362 + 64 * m) 64 = 48224 + m /\ MOD (3086362 + 64 * m) 64 = 26"
    { apply div_is { arith } { arith } }
  have v6 "DIV (98763584 + n + 2048 * m) 32 = 3086362 + 64 * m /\ MOD (98763584 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 48224 + m /\ MOD (w) 65536 = 26624 + t + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (48224 + m) 32 = 1507 /\ MOD (48224 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, rn, rm]
qed

theorem trip_vldr8: !t n m.
  t < 32 /\ n < 31 /\ m < 31 ==>
  decode (encode (Vector (Vldr 8 t n m))) = Vector (Vldr 8 t n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vldr 8 t n m))" { exists "encode (Vector (Vldr 8 t n m))"; simp }
  have wd "w = encode (Vector (Vldr 8 t n m))" { assumption }
  have we "w = 4234176512 + t + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vldr 8 t n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 2019 /\ MOD (w) 2097152 = 26624 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 132318016 + n + 2048 * m /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 4134938 + 64 * m /\ MOD (w) 1024 = t + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 1009 /\ MOD (w) 4194304 = 2123776 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 252 /\ MOD (w) 16777216 = 6318080 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (4134938 + 64 * m) 64 = 64608 + m /\ MOD (4134938 + 64 * m) 64 = 26"
    { apply div_is { arith } { arith } }
  have v6 "DIV (132318016 + n + 2048 * m) 32 = 4134938 + 64 * m /\ MOD (132318016 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 64608 + m /\ MOD (w) 65536 = 26624 + t + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (64608 + m) 32 = 2019 /\ MOD (64608 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, rn, rm]
qed

theorem trip_vldr16: !t n m.
  t < 32 /\ n < 31 /\ m < 31 ==>
  decode (encode (Vector (Vldr 16 t n m))) = Vector (Vldr 16 t n m)
proof
  intro
  obtain "?w. w = encode (Vector (Vldr 16 t n m))" { exists "encode (Vector (Vldr 16 t n m))"; simp }
  have wd "w = encode (Vector (Vldr 16 t n m))" { assumption }
  have we "w = 1021339648 + t + 32 * n + 65536 * m" { rewrite [wd, encode_def]; simp [vencode_def]; arith }
  have back "encode (Vector (Vldr 16 t n m)) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 2097152 = 487 /\ MOD (w) 2097152 = 26624 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 32 = 31916864 + n + 2048 * m /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 1024 = 997402 + 64 * m /\ MOD (w) 1024 = t + 32 * n"
    { apply div_is { arith } { arith } }
  have v3 "DIV (w) 4194304 = 243 /\ MOD (w) 4194304 = 2123776 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v4 "DIV (w) 16777216 = 60 /\ MOD (w) 16777216 = 14706688 + t + 32 * n + 65536 * m"
    { apply div_is { arith } { arith } }
  have v5 "DIV (997402 + 64 * m) 64 = 15584 + m /\ MOD (997402 + 64 * m) 64 = 26"
    { apply div_is { arith } { arith } }
  have v6 "DIV (31916864 + n + 2048 * m) 32 = 997402 + 64 * m /\ MOD (31916864 + n + 2048 * m) 32 = n"
    { apply div_is { arith } { arith } }
  have v7 "DIV (w) 65536 = 15584 + m /\ MOD (w) 65536 = 26624 + t + 32 * n"
    { apply div_is { arith } { arith } }
  have v8 "DIV (15584 + m) 32 = 487 /\ MOD (15584 + m) 32 = m"
    { apply div_is { arith } { arith } }
  have rn "n = 31 <=> F" { split { intro; arith } { intro; absurd } }
  have rm "m = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]; arith }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] }
  have own "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, rn, rm] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, v5, v6, v7, v8, rn, rm]
qed

theorem trip_ldrx: !t i.
  t < 31 /\ i = 8 * DIV i 8 /\ DIV i 8 < 4096 ==>
  decode (encode (Ldrx t i)) = Ldrx t i
proof
  intro
  obtain "?w. w = encode (Ldrx t i)" { exists "encode (Ldrx t i)"; simp }
  obtain "?k. k = DIV i 8" { exists "DIV i 8"; simp }
  have kd "i = 8 * k" { arith }
  have kb "k < 4096" { arith }
  clear h2 h5
  have wd "w = encode (Ldrx t i)" { assumption }
  have we "w = 4181722080 + t + 1024 * k" { rewrite [wd, encode_def, kd]; arith }
  have back "encode (Ldrx t i) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h4
  have v0 "DIV (w) 32 = 130678815 + 32 * k /\ MOD (w) 32 = t"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 1024 = 4083712 + k /\ MOD (w) 1024 = 992 + t"
    { apply div_is { arith } { arith } }
  have v2 "DIV (w) 4194304 = 997 /\ MOD (w) 4194304 = 992 + t + 1024 * k"
    { apply div_is { arith } { arith } }
  have v3 "DIV (130678815 + 32 * k) 32 = 4083712 + k /\ MOD (130678815 + 32 * k) 32 = 31"
    { apply div_is { arith } { arith } }
  have v4 "DIV (4083712 + k) 4096 = 997 /\ MOD (4083712 + k) 4096 = k"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have rt "t = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4]; arith }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4] }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { simp [v0, v1, v2, v3, v4] }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4] }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2, v3, v4] }
  have own "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, v3, v4, rt] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, v3, v4, rt, kd]
qed

theorem trip_adr: !d off.
  d < 31 /\ sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off ==>
  decode (encode (Adr d off)) = Adr d off
proof
  intro
  obtain "?w. w = encode (Adr d off)" { exists "encode (Adr d off)"; simp }
  obtain "?j. j = MOD (DIV off 4) 524288" { exists "MOD (DIV off 4) 524288"; simp }
  have jd "MOD (DIV off 4) 524288 = j" { rewrite [h4] }
  have p "0 < 524288" { simp }
  note m div_mod "DIV off 4" "524288"
  have jb "j < 524288" { rewrite [h4]; arith }
  have js "sext 262144 18446744073707454464 j = off" { rewrite [h4]; assumption }
  clear h4 m p h2
  have wd "w = encode (Adr d off)" { assumption }
  have we "w = 268435456 + 32 * j + d" { rewrite [wd, encode_def, jd]; arith }
  have back "encode (Adr d off) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 32 = 8388608 + j /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 16777216 = 16 /\ MOD (w) 16777216 = 32 * j + d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (8388608 + j) 524288 = 16 /\ MOD (8388608 + j) 524288 = j"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have own "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, rd] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, rd, js]
qed

theorem trip_cbz: !d off.
  d < 31 /\ sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off ==>
  decode (encode (Cbz d off)) = Cbz d off
proof
  intro
  obtain "?w. w = encode (Cbz d off)" { exists "encode (Cbz d off)"; simp }
  obtain "?j. j = MOD (DIV off 4) 524288" { exists "MOD (DIV off 4) 524288"; simp }
  have jd "MOD (DIV off 4) 524288 = j" { rewrite [h4] }
  have p "0 < 524288" { simp }
  note m div_mod "DIV off 4" "524288"
  have jb "j < 524288" { rewrite [h4]; arith }
  have js "sext 262144 18446744073707454464 j = off" { rewrite [h4]; assumption }
  clear h4 m p h2
  have wd "w = encode (Cbz d off)" { assumption }
  have we "w = 3019898880 + 32 * j + d" { rewrite [wd, encode_def, jd]; arith }
  have back "encode (Cbz d off) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h3
  have v0 "DIV (w) 32 = 94371840 + j /\ MOD (w) 32 = d"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 16777216 = 180 /\ MOD (w) 16777216 = 32 * j + d"
    { apply div_is { arith } { arith } }
  have v2 "DIV (94371840 + j) 524288 = 180 /\ MOD (94371840 + j) 524288 = j"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n40 "DIV w 1024 = 1805418 <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n50 "DIV w 1024 = 246561 <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have rd "d = 31 <=> F" { split { intro; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2] }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { simp [v0, v1, v2] }
  have own "DIV w 16777216 = 180 /\ ~((MOD w 32) = 31) <=> T" { simp [v0, v1, v2, rd] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, rd, js]
qed

theorem trip_branch: !off.
  sext 33554432 18446744073441116160 (MOD (DIV off 4) 67108864) = off ==>
  decode (encode (Branch off)) = Branch off
proof
  intro
  obtain "?w. w = encode (Branch off)" { exists "encode (Branch off)"; simp }
  obtain "?j. j = MOD (DIV off 4) 67108864" { exists "MOD (DIV off 4) 67108864"; simp }
  have jd "MOD (DIV off 4) 67108864 = j" { rewrite [h3] }
  have p "0 < 67108864" { simp }
  note m div_mod "DIV off 4" "67108864"
  have jb "j < 67108864" { rewrite [h3]; arith }
  have js "sext 33554432 18446744073441116160 j = off" { rewrite [h3]; assumption }
  clear h3 m p h1
  have wd "w = encode (Branch off)" { assumption }
  have we "w = 335544320 + j" { rewrite [wd, encode_def, jd]; arith }
  have back "encode (Branch off) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 67108864 = 5 /\ MOD (w) 67108864 = j"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 32" { simp }; note dk div_mod "w" "32"; arith } { intro; absurd } }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 32" { simp }; note dk div_mod "w" "32"; arith } { intro; absurd } }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 16777216" { simp }; note dk div_mod "w" "16777216"; arith } { intro; absurd } }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { split { intro; have pk "0 < 16777216" { simp }; note dk div_mod "w" "16777216"; arith } { intro; absurd } }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { split { intro; have pk "0 < 16777216" { simp }; note dk div_mod "w" "16777216"; arith } { intro; absurd } }
  have n28 "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> F" { split { intro; have pk "0 < 16777216" { simp }; note dk div_mod "w" "16777216"; arith } { intro; absurd } }
  have n29 "DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n30 "DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n31 "DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n32 "DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n33 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n34 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n35 "DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n36 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n37 "DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n38 "DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n39 "DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n40 "DIV w 1024 = 1805418 <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n41 "DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n42 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n43 "DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n44 "DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n45 "DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n46 "DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n47 "DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n48 "DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n49 "DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n50 "DIV w 1024 = 246561 <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n51 "DIV w 16777216 = 180 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 16777216" { simp }; note dk div_mod "w" "16777216"; arith } { intro; absurd } }
  clear we back
  have own "DIV w 67108864 = 5 <=> T" { simp [v0] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, js]
qed

theorem trip_bne: !off.
  sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off ==>
  decode (encode (Bne off)) = Bne off
proof
  intro
  obtain "?w. w = encode (Bne off)" { exists "encode (Bne off)"; simp }
  obtain "?j. j = MOD (DIV off 4) 524288" { exists "MOD (DIV off 4) 524288"; simp }
  have jd "MOD (DIV off 4) 524288 = j" { rewrite [h3] }
  have p "0 < 524288" { simp }
  note m div_mod "DIV off 4" "524288"
  have jb "j < 524288" { rewrite [h3]; arith }
  have js "sext 262144 18446744073707454464 j = off" { rewrite [h3]; assumption }
  clear h3 m p h1
  have wd "w = encode (Bne off)" { assumption }
  have we "w = 1409286145 + 32 * j" { rewrite [wd, encode_def, jd]; arith }
  have back "encode (Bne off) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 32 = 44040192 + j /\ MOD (w) 32 = 1"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 1 + 32 * j"
    { apply div_is { arith } { arith } }
  have v2 "DIV (44040192 + j) 524288 = 84 /\ MOD (44040192 + j) 524288 = j"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2] }
  have own "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> T" { simp [v0, v1, v2] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, js]
qed

theorem trip_blo: !off.
  sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off ==>
  decode (encode (Blo off)) = Blo off
proof
  intro
  obtain "?w. w = encode (Blo off)" { exists "encode (Blo off)"; simp }
  obtain "?j. j = MOD (DIV off 4) 524288" { exists "MOD (DIV off 4) 524288"; simp }
  have jd "MOD (DIV off 4) 524288 = j" { rewrite [h3] }
  have p "0 < 524288" { simp }
  note m div_mod "DIV off 4" "524288"
  have jb "j < 524288" { rewrite [h3]; arith }
  have js "sext 262144 18446744073707454464 j = off" { rewrite [h3]; assumption }
  clear h3 m p h1
  have wd "w = encode (Blo off)" { assumption }
  have we "w = 1409286147 + 32 * j" { rewrite [wd, encode_def, jd]; arith }
  have back "encode (Blo off) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 32 = 44040192 + j /\ MOD (w) 32 = 3"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 3 + 32 * j"
    { apply div_is { arith } { arith } }
  have v2 "DIV (44040192 + j) 524288 = 84 /\ MOD (44040192 + j) 524288 = j"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2] }
  have own "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> T" { simp [v0, v1, v2] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, js]
qed

theorem trip_bhs: !off.
  sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off ==>
  decode (encode (Bhs off)) = Bhs off
proof
  intro
  obtain "?w. w = encode (Bhs off)" { exists "encode (Bhs off)"; simp }
  obtain "?j. j = MOD (DIV off 4) 524288" { exists "MOD (DIV off 4) 524288"; simp }
  have jd "MOD (DIV off 4) 524288 = j" { rewrite [h3] }
  have p "0 < 524288" { simp }
  note m div_mod "DIV off 4" "524288"
  have jb "j < 524288" { rewrite [h3]; arith }
  have js "sext 262144 18446744073707454464 j = off" { rewrite [h3]; assumption }
  clear h3 m p h1
  have wd "w = encode (Bhs off)" { assumption }
  have we "w = 1409286146 + 32 * j" { rewrite [wd, encode_def, jd]; arith }
  have back "encode (Bhs off) = w" { rewrite [wd] }
  rewrite [back]
  clear wd h2
  have v0 "DIV (w) 32 = 44040192 + j /\ MOD (w) 32 = 2"
    { apply div_is { arith } { arith } }
  have v1 "DIV (w) 16777216 = 84 /\ MOD (w) 16777216 = 2 + 32 * j"
    { apply div_is { arith } { arith } }
  have v2 "DIV (44040192 + j) 524288 = 84 /\ MOD (44040192 + j) 524288 = j"
    { apply div_is { arith } { arith } }
  have n0 "DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n1 "DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n2 "DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n3 "DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n4 "DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n5 "DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n6 "DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n7 "DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n8 "DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n9 "DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n12 "DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n13 "DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n14 "DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n15 "DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n16 "DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) <=> F" { split { intro; have pk "0 < 2097152" { simp }; note dk div_mod "w" "2097152"; arith } { intro; absurd } }
  have n17 "DIV w 4194304 = 836 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n18 "DIV w 4194304 = 580 /\ MOD w 1024 = 1023 <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n19 "DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n20 "DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n21 "DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n23 "DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 1024" { simp }; note dk div_mod "w" "1024"; arith } { intro; absurd } }
  have n24 "DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  have n25 "DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) <=> F" { split { intro; have pk "0 < 4194304" { simp }; note dk div_mod "w" "4194304"; arith } { intro; absurd } }
  clear we back
  have n10 "DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n11 "DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2]; arith }
  have n22 "DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) <=> F" { simp [v0, v1, v2] }
  have n26 "DIV w 16777216 = 84 /\ MOD w 32 = 1 <=> F" { simp [v0, v1, v2] }
  have n27 "DIV w 16777216 = 84 /\ MOD w 32 = 3 <=> F" { simp [v0, v1, v2] }
  have own "DIV w 16777216 = 84 /\ MOD w 32 = 2 <=> T" { simp [v0, v1, v2] }
  rewrite [decode_def]
  rewrite [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27]
  rewrite [own]
  rewrite [cond_false, cond_true]
  simp [reg_def, v0, v1, v2, js]
qed

theorem understood_is: !w x. (names18 w <=> F) ==> decode w = x ==> understood w = x
proof intro; unfold [understood_def]; rewrite [h1, cond_false]; assumption qed

theorem understood_none: !w. decode w = Undefined ==> understood w = Undefined
proof intro; unfold [understood_def]; by_cases "names18 w" >> simp [h1, h2] qed

theorem dec_by: !w x. w = encode x ==> (names18 (encode x) <=> F) ==> decode (encode x) = x ==> understood w = x
proof intro; rewrite [h1]; apply understood_is >> assumption qed
