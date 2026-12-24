pub(super) const TURNS: &str = r#"
theorem turn_two: !a b. a < 256 ==> b < 256 ==> DIV (aone 1 3 (a + 256 * b)) 281474976710656 = b + 256 * a
proof
  intro
  have d0 "DIV (a + 256 * b) 256 = b" { apply arith_div "a + 256 * b" "256" "b" "a" >> arith }
  have m0 "MOD (a + 256 * b) 256 = a" { apply arith_mod "a + 256 * b" "256" "b" "a" >> arith }
  have d1 "DIV (b) 256 = 0" { apply arith_div "b" "256" "0" "b" >> arith }
  have m1 "MOD (b) 256 = b" { apply arith_mod "b" "256" "0" "b" >> arith }
  have dz "DIV 0 256 = 0" { arith }
  have mz "MOD 0 256 = 0" { arith }
  rewrite [swap_spread, d0, m0, d1, m1, dz, mz]
  arith
qed
theorem turn_of_two: !x a b. a < 256 ==> b < 256 ==> a + 256 * b = x ==> DIV (aone 1 3 x) 281474976710656 = b + 256 * a
proof
  intro
  have even "x = a + 256 * b" { arith }
  rewrite [even]; apply turn_two >> assumption
qed
theorem turn_home_two: !x. x < 65536 ==> DIV (aone 1 3 (DIV (aone 1 3 x) 281474976710656)) 281474976710656 = x
proof
  intro
  have there "DIV (aone 1 3 x) 281474976710656 = (DIV x 256) + 256 * ((MOD x 256))" { apply turn_of_two "x" "MOD x 256" "DIV x 256" >> arith }
  have back "DIV (aone 1 3 ((DIV x 256) + 256 * ((MOD x 256)))) 281474976710656 = (MOD x 256) + 256 * ((DIV x 256))" { apply turn_two "DIV x 256" "MOD x 256" >> arith }
  rewrite [there, back]; arith
qed
theorem turn_four: !a b c d. a < 256 ==> b < 256 ==> c < 256 ==> d < 256 ==> DIV (aone 1 3 (a + 256 * (b + 256 * (c + 256 * d)))) 4294967296 = d + 256 * (c + 256 * (b + 256 * a))
proof
  intro
  have d0 "DIV (a + 256 * (b + 256 * (c + 256 * d))) 256 = b + 256 * (c + 256 * d)" { apply arith_div "a + 256 * (b + 256 * (c + 256 * d))" "256" "b + 256 * (c + 256 * d)" "a" >> arith }
  have m0 "MOD (a + 256 * (b + 256 * (c + 256 * d))) 256 = a" { apply arith_mod "a + 256 * (b + 256 * (c + 256 * d))" "256" "b + 256 * (c + 256 * d)" "a" >> arith }
  have d1 "DIV (b + 256 * (c + 256 * d)) 256 = c + 256 * d" { apply arith_div "b + 256 * (c + 256 * d)" "256" "c + 256 * d" "b" >> arith }
  have m1 "MOD (b + 256 * (c + 256 * d)) 256 = b" { apply arith_mod "b + 256 * (c + 256 * d)" "256" "c + 256 * d" "b" >> arith }
  have d2 "DIV (c + 256 * d) 256 = d" { apply arith_div "c + 256 * d" "256" "d" "c" >> arith }
  have m2 "MOD (c + 256 * d) 256 = c" { apply arith_mod "c + 256 * d" "256" "d" "c" >> arith }
  have d3 "DIV (d) 256 = 0" { apply arith_div "d" "256" "0" "d" >> arith }
  have m3 "MOD (d) 256 = d" { apply arith_mod "d" "256" "0" "d" >> arith }
  have dz "DIV 0 256 = 0" { arith }
  have mz "MOD 0 256 = 0" { arith }
  rewrite [swap_spread, d0, m0, d1, m1, d2, m2, d3, m3, dz, mz]
  arith
qed
theorem turn_of_four: !x a b c d. a < 256 ==> b < 256 ==> c < 256 ==> d < 256 ==> a + 256 * (b + 256 * (c + 256 * d)) = x ==> DIV (aone 1 3 x) 4294967296 = d + 256 * (c + 256 * (b + 256 * a))
proof
  intro
  have even "x = a + 256 * (b + 256 * (c + 256 * d))" { arith }
  rewrite [even]; apply turn_four >> assumption
qed
theorem turn_home_four: !x. x < 4294967296 ==> DIV (aone 1 3 (DIV (aone 1 3 x) 4294967296)) 4294967296 = x
proof
  intro
  have there "DIV (aone 1 3 x) 4294967296 = (DIV ((DIV ((DIV x 256)) 256)) 256) + 256 * ((MOD (DIV ((DIV x 256)) 256) 256) + 256 * ((MOD (DIV x 256) 256) + 256 * ((MOD x 256))))" { apply turn_of_four "x" "MOD x 256" "MOD (DIV x 256) 256" "MOD (DIV ((DIV x 256)) 256) 256" "DIV ((DIV ((DIV x 256)) 256)) 256" >> arith }
  have back "DIV (aone 1 3 ((DIV ((DIV ((DIV x 256)) 256)) 256) + 256 * ((MOD (DIV ((DIV x 256)) 256) 256) + 256 * ((MOD (DIV x 256) 256) + 256 * ((MOD x 256)))))) 4294967296 = (MOD x 256) + 256 * ((MOD (DIV x 256) 256) + 256 * ((MOD (DIV ((DIV x 256)) 256) 256) + 256 * ((DIV ((DIV ((DIV x 256)) 256)) 256))))" { apply turn_four "DIV ((DIV ((DIV x 256)) 256)) 256" "MOD (DIV ((DIV x 256)) 256) 256" "MOD (DIV x 256) 256" "MOD x 256" >> arith }
  rewrite [there, back]; arith
qed
theorem turn_eight: !a b c d e f g i. a < 256 ==> b < 256 ==> c < 256 ==> d < 256 ==> e < 256 ==> f < 256 ==> g < 256 ==> i < 256 ==> aone 1 3 (a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))))) = i + 256 * (g + 256 * (f + 256 * (e + 256 * (d + 256 * (c + 256 * (b + 256 * a))))))
proof
  intro
  have d0 "DIV (a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))))) 256 = b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))" { apply arith_div "a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))))" "256" "b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))" "a" >> arith }
  have m0 "MOD (a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))))) 256 = a" { apply arith_mod "a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))))" "256" "b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))" "a" >> arith }
  have d1 "DIV (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))) 256 = c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))" { apply arith_div "b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))" "256" "c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))" "b" >> arith }
  have m1 "MOD (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))) 256 = b" { apply arith_mod "b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))" "256" "c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))" "b" >> arith }
  have d2 "DIV (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))) 256 = d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))" { apply arith_div "c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))" "256" "d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))" "c" >> arith }
  have m2 "MOD (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))) 256 = c" { apply arith_mod "c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))" "256" "d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))" "c" >> arith }
  have d3 "DIV (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))) 256 = e + 256 * (f + 256 * (g + 256 * i))" { apply arith_div "d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))" "256" "e + 256 * (f + 256 * (g + 256 * i))" "d" >> arith }
  have m3 "MOD (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))) 256 = d" { apply arith_mod "d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))" "256" "e + 256 * (f + 256 * (g + 256 * i))" "d" >> arith }
  have d4 "DIV (e + 256 * (f + 256 * (g + 256 * i))) 256 = f + 256 * (g + 256 * i)" { apply arith_div "e + 256 * (f + 256 * (g + 256 * i))" "256" "f + 256 * (g + 256 * i)" "e" >> arith }
  have m4 "MOD (e + 256 * (f + 256 * (g + 256 * i))) 256 = e" { apply arith_mod "e + 256 * (f + 256 * (g + 256 * i))" "256" "f + 256 * (g + 256 * i)" "e" >> arith }
  have d5 "DIV (f + 256 * (g + 256 * i)) 256 = g + 256 * i" { apply arith_div "f + 256 * (g + 256 * i)" "256" "g + 256 * i" "f" >> arith }
  have m5 "MOD (f + 256 * (g + 256 * i)) 256 = f" { apply arith_mod "f + 256 * (g + 256 * i)" "256" "g + 256 * i" "f" >> arith }
  have d6 "DIV (g + 256 * i) 256 = i" { apply arith_div "g + 256 * i" "256" "i" "g" >> arith }
  have m6 "MOD (g + 256 * i) 256 = g" { apply arith_mod "g + 256 * i" "256" "i" "g" >> arith }
  have d7 "DIV (i) 256 = 0" { apply arith_div "i" "256" "0" "i" >> arith }
  have m7 "MOD (i) 256 = i" { apply arith_mod "i" "256" "0" "i" >> arith }
  have dz "DIV 0 256 = 0" { arith }
  have mz "MOD 0 256 = 0" { arith }
  rewrite [swap_spread, d0, m0, d1, m1, d2, m2, d3, m3, d4, m4, d5, m5, d6, m6, d7, m7, dz, mz]
  arith
qed
theorem turn_of_eight: !x a b c d e f g i. a < 256 ==> b < 256 ==> c < 256 ==> d < 256 ==> e < 256 ==> f < 256 ==> g < 256 ==> i < 256 ==> a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i)))))) = x ==> aone 1 3 x = i + 256 * (g + 256 * (f + 256 * (e + 256 * (d + 256 * (c + 256 * (b + 256 * a))))))
proof
  intro
  have even "x = a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * i))))))" { arith }
  rewrite [even]; apply turn_eight >> assumption
qed
theorem turn_home_eight: !x. x < 18446744073709551616 ==> aone 1 3 (aone 1 3 x) = x
proof
  intro
  have there "aone 1 3 x = (DIV ((DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256)) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV x 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV x 256)) 256) 256) + 256 * ((MOD (DIV x 256) 256) + 256 * ((MOD x 256))))))))" { apply turn_of_eight "x" "MOD x 256" "MOD (DIV x 256) 256" "MOD (DIV ((DIV x 256)) 256) 256" "MOD (DIV ((DIV ((DIV x 256)) 256)) 256) 256" "MOD (DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256) 256" "MOD (DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256) 256" "MOD (DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256) 256" "DIV ((DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256)) 256" >> arith }
  have back "aone 1 3 ((DIV ((DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256)) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV x 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV x 256)) 256) 256) + 256 * ((MOD (DIV x 256) 256) + 256 * ((MOD x 256))))))))) = (MOD x 256) + 256 * ((MOD (DIV x 256) 256) + 256 * ((MOD (DIV ((DIV x 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV x 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256) 256) + 256 * ((MOD (DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256) 256) + 256 * ((DIV ((DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256)) 256))))))))" { apply turn_eight "DIV ((DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256)) 256" "MOD (DIV ((DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256)) 256) 256" "MOD (DIV ((DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256)) 256) 256" "MOD (DIV ((DIV ((DIV ((DIV x 256)) 256)) 256)) 256) 256" "MOD (DIV ((DIV ((DIV x 256)) 256)) 256) 256" "MOD (DIV ((DIV x 256)) 256) 256" "MOD (DIV x 256) 256" "MOD x 256" >> arith }
  rewrite [there, back]; arith
qed
"#;
