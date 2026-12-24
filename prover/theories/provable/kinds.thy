define kind_of k = (if spec_code k = 0 then 8 else MOD (spec_code k) 64);

theorem code_97: spec_code 97 = 321
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_108: spec_code 108 = 322
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_118: spec_code 118 = 387
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_99: spec_code 99 = 388
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_98: spec_code 98 = 325
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_1129270594: spec_code 1129270594 = 337
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_1162956112: spec_code 1162956112 = 338
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_1229869908: spec_code 1229869908 = 327766
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_1380271692: spec_code 1380271692 = 78
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_1111839809: spec_code 1111839809 = 80
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_29793: spec_code 29793 = 65671
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_29814: spec_code 29814 = 134
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_1936023916: spec_code 1936023916 = 329
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_4276819: spec_code 4276819 = 341
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_4474182: spec_code 4474182 = 154
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_4543553: spec_code 4543553 = 98
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_6647396: spec_code 6647396 = 35
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_362157264467: spec_code 362157264467 = 339
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_75064289870676: spec_code 75064289870676 = 340
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_91556913366340: spec_code 91556913366340 = 88
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_71826136190277: spec_code 71826136190277 = 79
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_422608071022: spec_code 422608071022 = 8
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_5282251034609668165: spec_code 5282251034609668165 = 393303
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_336103032132: spec_code 336103032132 = 153
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_18946016918459461: spec_code 18946016918459461 = 65630
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_465558138209: spec_code 465558138209 = 1421
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_110386672660069: spec_code 110386672660069 = 394
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_280654073677: spec_code 280654073677 = 157
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_32765882169189741: spec_code 32765882169189741 = 1420
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_28258988386250853: spec_code 28258988386250853 = 23179
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_71753121547600: spec_code 71753121547600 = 155
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_90457652675155: spec_code 90457652675155 = 156
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_91557097456468: spec_code 91557097456468 = 95
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_80600602329940: spec_code 80600602329940 = 96
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_71753121747524: spec_code 71753121747524 = 353
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

theorem code_none: !k. ~(k = 97) ==> ~(k = 108) ==> ~(k = 118) ==> ~(k = 99) ==> ~(k = 98) ==> ~(k = 1129270594) ==> ~(k = 1162956112) ==> ~(k = 1229869908) ==> ~(k = 1380271692) ==> ~(k = 1111839809) ==> ~(k = 29793) ==> ~(k = 29814) ==> ~(k = 1936023916) ==> ~(k = 4276819) ==> ~(k = 4474182) ==> ~(k = 4543553) ==> ~(k = 6647396) ==> ~(k = 362157264467) ==> ~(k = 75064289870676) ==> ~(k = 91556913366340) ==> ~(k = 71826136190277) ==> ~(k = 422608071022) ==> ~(k = 5282251034609668165) ==> ~(k = 336103032132) ==> ~(k = 18946016918459461) ==> ~(k = 465558138209) ==> ~(k = 110386672660069) ==> ~(k = 280654073677) ==> ~(k = 32765882169189741) ==> ~(k = 28258988386250853) ==> ~(k = 71753121547600) ==> ~(k = 90457652675155) ==> ~(k = 91557097456468) ==> ~(k = 80600602329940) ==> ~(k = 71753121747524) ==> spec_code k = 0
proof
  intro; simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]
qed

theorem kind_a: !k. kind_of k = 1 <=> k = 97
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { assumption }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_97]
qed

theorem kind_l: !k. kind_of k = 2 <=> k = 108
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { assumption }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_108]
qed

theorem kind_v: !k. kind_of k = 3 <=> k = 118
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { assumption }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_118]
qed

theorem kind_c: !k. kind_of k = 4 <=> k = 99
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { assumption }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_99]
qed

theorem kind_b: !k. kind_of k = 5 <=> k = 98
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { assumption }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_98]
qed

theorem kind_tv: !k. kind_of k = 6 <=> k = 29814
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { assumption }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_29814]
qed

theorem kind_ta: !k. kind_of k = 7 <=> k = 29793
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { assumption }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_29793]
qed

theorem kind_define: !k. kind_of k = 10 <=> k = 110386672660069
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { assumption }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_110386672660069]
qed

theorem kind_deftype: !k. kind_of k = 11 <=> k = 28258988386250853
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { assumption }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_28258988386250853]
qed

theorem kind_theorem: !k. kind_of k = 12 <=> k = 32765882169189741
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { assumption }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_32765882169189741]
qed

theorem kind_lemma: !k. kind_of k = 13 <=> k = 465558138209
proof
  intro; split
  { intro; unfold_at h1 [kind_of_def]
    by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
    by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
    by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
    by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
    by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
    by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
    by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
    by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
    by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
    by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
    by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
    by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
    by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
    by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
    by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
    by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
    by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
    by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
    by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
    by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
    by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
    by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
    by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
    by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
    by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
    by_cases "k = 465558138209" { assumption }
    by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
    by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
    by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
    by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
    by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
    by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
    by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
    by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
    by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
    have z "spec_code k = 0" { apply code_none >> assumption }; simp_at h1 [z]; absurd }
  intro; rewrite [h1]; simp [kind_of_def, code_465558138209]
qed

theorem kind_zero: !k. kind_of k = 0 ==> F
proof
  intro; unfold_at h1 [kind_of_def]
  by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
  by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
  by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
  by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
  by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
  by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
  by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
  by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
  by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
  by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
  by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
  by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
  by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
  by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
  by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
  by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
  by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
  by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
  by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
  by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
  by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
  by_cases "k = 422608071022" { simp_at h1 [h23, code_422608071022]; absurd }
  by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
  by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
  by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
  by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
  by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
  by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
  by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
  by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
  by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
  by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
  by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
  by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
  by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
  have z "spec_code k = 0" { apply code_none >> assumption }
  simp_at h1 [z]; absurd
qed

theorem kind_open: !k. kind_of k = 8 ==> spec_code k = 0 \/ k = 422608071022
proof
  intro; unfold_at h1 [kind_of_def]
  by_cases "k = 97" { simp_at h1 [h2, code_97]; absurd }
  by_cases "k = 108" { simp_at h1 [h3, code_108]; absurd }
  by_cases "k = 118" { simp_at h1 [h4, code_118]; absurd }
  by_cases "k = 99" { simp_at h1 [h5, code_99]; absurd }
  by_cases "k = 98" { simp_at h1 [h6, code_98]; absurd }
  by_cases "k = 1129270594" { simp_at h1 [h7, code_1129270594]; absurd }
  by_cases "k = 1162956112" { simp_at h1 [h8, code_1162956112]; absurd }
  by_cases "k = 1229869908" { simp_at h1 [h9, code_1229869908]; absurd }
  by_cases "k = 1380271692" { simp_at h1 [h10, code_1380271692]; absurd }
  by_cases "k = 1111839809" { simp_at h1 [h11, code_1111839809]; absurd }
  by_cases "k = 29793" { simp_at h1 [h12, code_29793]; absurd }
  by_cases "k = 29814" { simp_at h1 [h13, code_29814]; absurd }
  by_cases "k = 1936023916" { simp_at h1 [h14, code_1936023916]; absurd }
  by_cases "k = 4276819" { simp_at h1 [h15, code_4276819]; absurd }
  by_cases "k = 4474182" { simp_at h1 [h16, code_4474182]; absurd }
  by_cases "k = 4543553" { simp_at h1 [h17, code_4543553]; absurd }
  by_cases "k = 6647396" { simp_at h1 [h18, code_6647396]; absurd }
  by_cases "k = 362157264467" { simp_at h1 [h19, code_362157264467]; absurd }
  by_cases "k = 75064289870676" { simp_at h1 [h20, code_75064289870676]; absurd }
  by_cases "k = 91556913366340" { simp_at h1 [h21, code_91556913366340]; absurd }
  by_cases "k = 71826136190277" { simp_at h1 [h22, code_71826136190277]; absurd }
  by_cases "k = 422608071022" { right; assumption }
  by_cases "k = 5282251034609668165" { simp_at h1 [h24, code_5282251034609668165]; absurd }
  by_cases "k = 336103032132" { simp_at h1 [h25, code_336103032132]; absurd }
  by_cases "k = 18946016918459461" { simp_at h1 [h26, code_18946016918459461]; absurd }
  by_cases "k = 465558138209" { simp_at h1 [h27, code_465558138209]; absurd }
  by_cases "k = 110386672660069" { simp_at h1 [h28, code_110386672660069]; absurd }
  by_cases "k = 280654073677" { simp_at h1 [h29, code_280654073677]; absurd }
  by_cases "k = 32765882169189741" { simp_at h1 [h30, code_32765882169189741]; absurd }
  by_cases "k = 28258988386250853" { simp_at h1 [h31, code_28258988386250853]; absurd }
  by_cases "k = 71753121547600" { simp_at h1 [h32, code_71753121547600]; absurd }
  by_cases "k = 90457652675155" { simp_at h1 [h33, code_90457652675155]; absurd }
  by_cases "k = 91557097456468" { simp_at h1 [h34, code_91557097456468]; absurd }
  by_cases "k = 80600602329940" { simp_at h1 [h35, code_80600602329940]; absurd }
  by_cases "k = 71753121747524" { simp_at h1 [h36, code_71753121747524]; absurd }
  have z "spec_code k = 0" { apply code_none >> assumption }
  left; assumption
qed

theorem code_head: spec_code 2073343602477354462516 = 0
proof simp [spec_code_def, spec_short_def, spec_middle_def, spec_long_def] qed

define line_kind (h:num -> num) a n p = kind_of (spec_key h a n p);

theorem kind_in_is: !h a n p. spec_kind_in h a n p = line_kind h a n p
proof simp [spec_kind_in_def, line_kind_def, kind_of_def] qed

define clean (h:num -> num) a n = (!i. text h a n i < 256);

theorem says_a: !h a n p. clean h a n /\ p <= n ==> (says (Byte 97 End) (text h a n) p <=> line_kind h a n p = 1)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 97 End)" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_a]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_l: !h a n p. clean h a n /\ p <= n ==> (says (Byte 108 End) (text h a n) p <=> line_kind h a n p = 2)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 108 End)" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_l]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_v: !h a n p. clean h a n /\ p <= n ==> (says (Byte 118 End) (text h a n) p <=> line_kind h a n p = 3)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 118 End)" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_v]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_c: !h a n p. clean h a n /\ p <= n ==> (says (Byte 99 End) (text h a n) p <=> line_kind h a n p = 4)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 99 End)" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_c]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_b: !h a n p. clean h a n /\ p <= n ==> (says (Byte 98 End) (text h a n) p <=> line_kind h a n p = 5)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 98 End)" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_b]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_tv: !h a n p. clean h a n /\ p <= n ==> (says (Byte 116 (Byte 118 End)) (text h a n) p <=> line_kind h a n p = 6)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 116 (Byte 118 End))" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_tv]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_ta: !h a n p. clean h a n /\ p <= n ==> (says (Byte 116 (Byte 97 End)) (text h a n) p <=> line_kind h a n p = 7)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 116 (Byte 97 End))" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_ta]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_define: !h a n p. clean h a n /\ p <= n ==> (says (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a n) p <=> line_kind h a n p = 10)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End))))))" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_define]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_deftype: !h a n p. clean h a n /\ p <= n ==> (says (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a n) p <=> line_kind h a n p = 11)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End)))))))" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_deftype]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_theorem: !h a n p. clean h a n /\ p <= n ==> (says (Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End))))))) (text h a n) p <=> line_kind h a n p = 12)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End)))))))" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_theorem]; { assumption | { simp [says_def]; assumption } }
qed

theorem says_lemma: !h a n p. clean h a n /\ p <= n ==> (says (Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End))))) (text h a n) p <=> line_kind h a n p = 13)
proof
  intro; unfold_at h1 [clean_def]; note k key_says "(Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End)))))" "h" "a" "n" "p"; simp_at k [h1, h2, sound_word_def, heavy_def]
  unfold [line_kind_def]; rewrite [kind_lemma]; { assumption | { simp [says_def]; assumption } }
qed

