define is_ldapr w = ((DIV w 1024 = 4075504 \/ DIV w 1024 = 3026928) /\ MOD (DIV w 32) 32 < 31 /\ MOD w 32 < 31);

define is_stlr w = ((DIV w 1024 = 3287039 \/ DIV w 1024 = 2238463) /\ MOD (DIV w 32) 32 < 31);

theorem stops_ldapr: !w. DIV w 1024 = 4075504 ==> decode w = Undefined
proof
  intro
  have pk "0 < 1024" { arith }; note dm div_mod "w" "1024"; cases dm
  have b "MOD w 1024 < 1024" { assumption }
  obtain "?r. w = 4173316096 + r /\ r < 1024" { exists "MOD w 1024"; split { arith } { assumption } }
  have we "w = 4173316096 + r" { assumption }; have rb "r < 1024" { assumption }
  have d2048 "DIV w 2048 = 2037752" { have z "DIV w 2048 = 2037752 /\ MOD w 2048 = 0 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d4096 "DIV w 4096 = 1018876" { have z "DIV w 4096 = 1018876 /\ MOD w 4096 = 0 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d8192 "DIV w 8192 = 509438" { have z "DIV w 8192 = 509438 /\ MOD w 8192 = 0 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d16384 "DIV w 16384 = 254719" { have z "DIV w 16384 = 254719 /\ MOD w 16384 = 0 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d32768 "DIV w 32768 = 127359" { have z "DIV w 32768 = 127359 /\ MOD w 32768 = 16384 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d65536 "DIV w 65536 = 63679" { have z "DIV w 65536 = 63679 /\ MOD w 65536 = 49152 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d131072 "DIV w 131072 = 31839" { have z "DIV w 131072 = 31839 /\ MOD w 131072 = 114688 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d524288 "DIV w 524288 = 7959" { have z "DIV w 524288 = 7959 /\ MOD w 524288 = 507904 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d2097152 "DIV w 2097152 = 1989" { have z "DIV w 2097152 = 1989 /\ MOD w 2097152 = 2080768 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d4194304 "DIV w 4194304 = 994" { have z "DIV w 4194304 = 994 /\ MOD w 4194304 = 4177920 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d8388608 "DIV w 8388608 = 497" { have z "DIV w 8388608 = 497 /\ MOD w 8388608 = 4177920 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d16777216 "DIV w 16777216 = 248" { have z "DIV w 16777216 = 248 /\ MOD w 16777216 = 12566528 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d33554432 "DIV w 33554432 = 124" { have z "DIV w 33554432 = 124 /\ MOD w 33554432 = 12566528 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d67108864 "DIV w 67108864 = 62" { have z "DIV w 67108864 = 62 /\ MOD w 67108864 = 12566528 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d536870912 "DIV w 536870912 = 7" { have z "DIV w 536870912 = 7 /\ MOD w 536870912 = 415219712 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d1073741824 "DIV w 1073741824 = 3" { have z "DIV w 1073741824 = 3 /\ MOD w 1073741824 = 952090624 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d2147483648 "DIV w 2147483648 = 1" { have z "DIV w 2147483648 = 1 /\ MOD w 2147483648 = 2025832448 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have n81066175 "DIV w 32 = 81066175 <=> F" { split { intro; arith } { intro; absurd } }
  have n81066303 "DIV w 32 = 81066303 <=> F" { split { intro; arith } { intro; absurd } }
  have n3596551104 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have n3573751839 "w = 3573751839 <=> F" { split { intro; arith } { intro; absurd } }
  clear h2 h3 h4 h5 we rb b
  rewrite [decode_def]
  rewrite [n81066175, n81066303, n3596551104, n3573751839]
  simp [h1, d2048, d4096, d8192, d16384, d32768, d65536, d131072, d524288, d2097152, d4194304, d8388608, d16777216, d33554432, d67108864, d536870912, d1073741824, d2147483648]
qed

theorem stops_ldapr_w: !w. DIV w 1024 = 3026928 ==> decode w = Undefined
proof
  intro
  have pk "0 < 1024" { arith }; note dm div_mod "w" "1024"; cases dm
  have b "MOD w 1024 < 1024" { assumption }
  obtain "?r. w = 3099574272 + r /\ r < 1024" { exists "MOD w 1024"; split { arith } { assumption } }
  have we "w = 3099574272 + r" { assumption }; have rb "r < 1024" { assumption }
  have d2048 "DIV w 2048 = 1513464" { have z "DIV w 2048 = 1513464 /\ MOD w 2048 = 0 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d4096 "DIV w 4096 = 756732" { have z "DIV w 4096 = 756732 /\ MOD w 4096 = 0 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d8192 "DIV w 8192 = 378366" { have z "DIV w 8192 = 378366 /\ MOD w 8192 = 0 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d16384 "DIV w 16384 = 189183" { have z "DIV w 16384 = 189183 /\ MOD w 16384 = 0 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d32768 "DIV w 32768 = 94591" { have z "DIV w 32768 = 94591 /\ MOD w 32768 = 16384 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d65536 "DIV w 65536 = 47295" { have z "DIV w 65536 = 47295 /\ MOD w 65536 = 49152 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d131072 "DIV w 131072 = 23647" { have z "DIV w 131072 = 23647 /\ MOD w 131072 = 114688 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d524288 "DIV w 524288 = 5911" { have z "DIV w 524288 = 5911 /\ MOD w 524288 = 507904 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d2097152 "DIV w 2097152 = 1477" { have z "DIV w 2097152 = 1477 /\ MOD w 2097152 = 2080768 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d4194304 "DIV w 4194304 = 738" { have z "DIV w 4194304 = 738 /\ MOD w 4194304 = 4177920 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d8388608 "DIV w 8388608 = 369" { have z "DIV w 8388608 = 369 /\ MOD w 8388608 = 4177920 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d16777216 "DIV w 16777216 = 184" { have z "DIV w 16777216 = 184 /\ MOD w 16777216 = 12566528 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d33554432 "DIV w 33554432 = 92" { have z "DIV w 33554432 = 92 /\ MOD w 33554432 = 12566528 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d67108864 "DIV w 67108864 = 46" { have z "DIV w 67108864 = 46 /\ MOD w 67108864 = 12566528 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d536870912 "DIV w 536870912 = 5" { have z "DIV w 536870912 = 5 /\ MOD w 536870912 = 415219712 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d1073741824 "DIV w 1073741824 = 2" { have z "DIV w 1073741824 = 2 /\ MOD w 1073741824 = 952090624 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d2147483648 "DIV w 2147483648 = 1" { have z "DIV w 2147483648 = 1 /\ MOD w 2147483648 = 952090624 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have n81066175 "DIV w 32 = 81066175 <=> F" { split { intro; arith } { intro; absurd } }
  have n81066303 "DIV w 32 = 81066303 <=> F" { split { intro; arith } { intro; absurd } }
  have n3596551104 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have n3573751839 "w = 3573751839 <=> F" { split { intro; arith } { intro; absurd } }
  clear h2 h3 h4 h5 we rb b
  rewrite [decode_def]
  rewrite [n81066175, n81066303, n3596551104, n3573751839]
  simp [h1, d2048, d4096, d8192, d16384, d32768, d65536, d131072, d524288, d2097152, d4194304, d8388608, d16777216, d33554432, d67108864, d536870912, d1073741824, d2147483648]
qed

theorem stops_stlr: !w. DIV w 1024 = 3287039 ==> decode w = Undefined
proof
  intro
  have pk "0 < 1024" { arith }; note dm div_mod "w" "1024"; cases dm
  have b "MOD w 1024 < 1024" { assumption }
  obtain "?r. w = 3365927936 + r /\ r < 1024" { exists "MOD w 1024"; split { arith } { assumption } }
  have we "w = 3365927936 + r" { assumption }; have rb "r < 1024" { assumption }
  have d2048 "DIV w 2048 = 1643519" { have z "DIV w 2048 = 1643519 /\ MOD w 2048 = 1024 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d4096 "DIV w 4096 = 821759" { have z "DIV w 4096 = 821759 /\ MOD w 4096 = 3072 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d8192 "DIV w 8192 = 410879" { have z "DIV w 8192 = 410879 /\ MOD w 8192 = 7168 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d16384 "DIV w 16384 = 205439" { have z "DIV w 16384 = 205439 /\ MOD w 16384 = 15360 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d32768 "DIV w 32768 = 102719" { have z "DIV w 32768 = 102719 /\ MOD w 32768 = 31744 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d65536 "DIV w 65536 = 51359" { have z "DIV w 65536 = 51359 /\ MOD w 65536 = 64512 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d131072 "DIV w 131072 = 25679" { have z "DIV w 131072 = 25679 /\ MOD w 131072 = 130048 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d524288 "DIV w 524288 = 6419" { have z "DIV w 524288 = 6419 /\ MOD w 524288 = 523264 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d2097152 "DIV w 2097152 = 1604" { have z "DIV w 2097152 = 1604 /\ MOD w 2097152 = 2096128 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d4194304 "DIV w 4194304 = 802" { have z "DIV w 4194304 = 802 /\ MOD w 4194304 = 2096128 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d8388608 "DIV w 8388608 = 401" { have z "DIV w 8388608 = 401 /\ MOD w 8388608 = 2096128 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d16777216 "DIV w 16777216 = 200" { have z "DIV w 16777216 = 200 /\ MOD w 16777216 = 10484736 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d33554432 "DIV w 33554432 = 100" { have z "DIV w 33554432 = 100 /\ MOD w 33554432 = 10484736 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d67108864 "DIV w 67108864 = 50" { have z "DIV w 67108864 = 50 /\ MOD w 67108864 = 10484736 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d536870912 "DIV w 536870912 = 6" { have z "DIV w 536870912 = 6 /\ MOD w 536870912 = 144702464 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d1073741824 "DIV w 1073741824 = 3" { have z "DIV w 1073741824 = 3 /\ MOD w 1073741824 = 144702464 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d2147483648 "DIV w 2147483648 = 1" { have z "DIV w 2147483648 = 1 /\ MOD w 2147483648 = 1218444288 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have n81066175 "DIV w 32 = 81066175 <=> F" { split { intro; arith } { intro; absurd } }
  have n81066303 "DIV w 32 = 81066303 <=> F" { split { intro; arith } { intro; absurd } }
  have n3596551104 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have n3573751839 "w = 3573751839 <=> F" { split { intro; arith } { intro; absurd } }
  clear h2 h3 h4 h5 we rb b
  rewrite [decode_def]
  rewrite [n81066175, n81066303, n3596551104, n3573751839]
  simp [h1, d2048, d4096, d8192, d16384, d32768, d65536, d131072, d524288, d2097152, d4194304, d8388608, d16777216, d33554432, d67108864, d536870912, d1073741824, d2147483648]
qed

theorem stops_stlr_w: !w. DIV w 1024 = 2238463 ==> decode w = Undefined
proof
  intro
  have pk "0 < 1024" { arith }; note dm div_mod "w" "1024"; cases dm
  have b "MOD w 1024 < 1024" { assumption }
  obtain "?r. w = 2292186112 + r /\ r < 1024" { exists "MOD w 1024"; split { arith } { assumption } }
  have we "w = 2292186112 + r" { assumption }; have rb "r < 1024" { assumption }
  have d2048 "DIV w 2048 = 1119231" { have z "DIV w 2048 = 1119231 /\ MOD w 2048 = 1024 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d4096 "DIV w 4096 = 559615" { have z "DIV w 4096 = 559615 /\ MOD w 4096 = 3072 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d8192 "DIV w 8192 = 279807" { have z "DIV w 8192 = 279807 /\ MOD w 8192 = 7168 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d16384 "DIV w 16384 = 139903" { have z "DIV w 16384 = 139903 /\ MOD w 16384 = 15360 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d32768 "DIV w 32768 = 69951" { have z "DIV w 32768 = 69951 /\ MOD w 32768 = 31744 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d65536 "DIV w 65536 = 34975" { have z "DIV w 65536 = 34975 /\ MOD w 65536 = 64512 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d131072 "DIV w 131072 = 17487" { have z "DIV w 131072 = 17487 /\ MOD w 131072 = 130048 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d524288 "DIV w 524288 = 4371" { have z "DIV w 524288 = 4371 /\ MOD w 524288 = 523264 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d2097152 "DIV w 2097152 = 1092" { have z "DIV w 2097152 = 1092 /\ MOD w 2097152 = 2096128 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d4194304 "DIV w 4194304 = 546" { have z "DIV w 4194304 = 546 /\ MOD w 4194304 = 2096128 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d8388608 "DIV w 8388608 = 273" { have z "DIV w 8388608 = 273 /\ MOD w 8388608 = 2096128 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d16777216 "DIV w 16777216 = 136" { have z "DIV w 16777216 = 136 /\ MOD w 16777216 = 10484736 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d33554432 "DIV w 33554432 = 68" { have z "DIV w 33554432 = 68 /\ MOD w 33554432 = 10484736 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d67108864 "DIV w 67108864 = 34" { have z "DIV w 67108864 = 34 /\ MOD w 67108864 = 10484736 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d536870912 "DIV w 536870912 = 4" { have z "DIV w 536870912 = 4 /\ MOD w 536870912 = 144702464 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d1073741824 "DIV w 1073741824 = 2" { have z "DIV w 1073741824 = 2 /\ MOD w 1073741824 = 144702464 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have d2147483648 "DIV w 2147483648 = 1" { have z "DIV w 2147483648 = 1 /\ MOD w 2147483648 = 144702464 + r" { apply div_is { arith } { arith } }; cases z; assumption }
  have n81066175 "DIV w 32 = 81066175 <=> F" { split { intro; arith } { intro; absurd } }
  have n81066303 "DIV w 32 = 81066303 <=> F" { split { intro; arith } { intro; absurd } }
  have n3596551104 "w = 3596551104 <=> F" { split { intro; arith } { intro; absurd } }
  have n3573751839 "w = 3573751839 <=> F" { split { intro; arith } { intro; absurd } }
  clear h2 h3 h4 h5 we rb b
  rewrite [decode_def]
  rewrite [n81066175, n81066303, n3596551104, n3573751839]
  simp [h1, d2048, d4096, d8192, d16384, d32768, d65536, d131072, d524288, d2097152, d4194304, d8388608, d16777216, d33554432, d67108864, d536870912, d1073741824, d2147483648]
qed

theorem ldapr_stops: !w. is_ldapr w ==> decode w = Undefined
proof
  intro; unfold_at h1 [is_ldapr_def]; have o "DIV w 1024 = 4075504 \/ DIV w 1024 = 3026928" { assumption }
  cases o { apply stops_ldapr; assumption } { apply stops_ldapr_w; assumption }
qed

theorem stlr_stops: !w. is_stlr w ==> decode w = Undefined
proof
  intro; unfold_at h1 [is_stlr_def]; have o "DIV w 1024 = 3287039 \/ DIV w 1024 = 2238463" { assumption }
  cases o { apply stops_stlr; assumption } { apply stops_stlr_w; assumption }
qed

theorem door_stops: !f lo hi p. ~(lo <= p /\ p + 4 <= hi) ==> within lo hi f p = Undefined
proof intro; unfold [within_def]; simp [h1] qed
