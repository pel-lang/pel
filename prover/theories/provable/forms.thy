theorem shape_ta: !j. spec_shape_at (j + 1) 2 1 = 0
proof
  apply num_induct
  { note e spec_shape_at_next "0" "2" "1"; simp_at e [spec_shape_at_0, spec_loaded_def]; simp [h1] }
  intro; have s "SUC n = n + 1" { arith }; rewrite [s]; note e spec_shape_at_next "n + 1" "2" "1"; rewrite [e, h1]; simp [spec_loaded_def]
qed

theorem form_ta: !j. spec_form 65671 (j + 1) = 1
proof intro; unfold [spec_form_def, spec_first_shape_def]; have a "MOD (DIV 65671 64) 1024 = 2" { simp }; have b "DIV 65671 65536 = 1" { simp }; rewrite [a, b, shape_ta]; simp [spec_loaded_def] qed

theorem form_a: spec_form 321 0 = 1 /\ spec_form 321 1 = 1
proof
  have s0 "spec_shape_at 0 5 0 = 5" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 5 0 = 1" { note e spec_shape_at_next "0" "5" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have a "MOD (DIV 321 64) 1024 = 5" { simp }; have b "DIV 321 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, spec_loaded_def]
qed

theorem form_l: spec_form 322 0 = 1 /\ spec_form 322 1 = 1
proof
  have s0 "spec_shape_at 0 5 0 = 5" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 5 0 = 1" { note e spec_shape_at_next "0" "5" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have a "MOD (DIV 322 64) 1024 = 5" { simp }; have b "DIV 322 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, spec_loaded_def]
qed

theorem form_v: spec_form 387 0 = 2 /\ spec_form 387 1 = 1
proof
  have s0 "spec_shape_at 0 6 0 = 6" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 6 0 = 1" { note e spec_shape_at_next "0" "6" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have a "MOD (DIV 387 64) 1024 = 6" { simp }; have b "DIV 387 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, spec_loaded_def]
qed

theorem form_c: spec_form 388 0 = 2 /\ spec_form 388 1 = 1
proof
  have s0 "spec_shape_at 0 6 0 = 6" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 6 0 = 1" { note e spec_shape_at_next "0" "6" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have a "MOD (DIV 388 64) 1024 = 6" { simp }; have b "DIV 388 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, spec_loaded_def]
qed

theorem form_b: spec_form 325 0 = 1 /\ spec_form 325 1 = 1
proof
  have s0 "spec_shape_at 0 5 0 = 5" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 5 0 = 1" { note e spec_shape_at_next "0" "5" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have a "MOD (DIV 325 64) 1024 = 5" { simp }; have b "DIV 325 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, spec_loaded_def]
qed

theorem form_tv: spec_form 134 0 = 2
proof
  have s0 "spec_shape_at 0 2 0 = 2" { rewrite [spec_shape_at_0] }
  have a "MOD (DIV 134 64) 1024 = 2" { simp }; have b "DIV 134 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, spec_loaded_def]
qed

theorem form_define: spec_form 394 0 = 2 /\ spec_form 394 1 = 1
proof
  have s0 "spec_shape_at 0 6 0 = 6" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 6 0 = 1" { note e spec_shape_at_next "0" "6" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have a "MOD (DIV 394 64) 1024 = 6" { simp }; have b "DIV 394 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, spec_loaded_def]
qed

theorem form_deftype: spec_form 23179 0 = 2 /\ spec_form 23179 1 = 2 /\ spec_form 23179 2 = 2 /\ spec_form 23179 3 = 1 /\ spec_form 23179 4 = 1
proof
  have s0 "spec_shape_at 0 362 0 = 362" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 362 0 = 90" { note e spec_shape_at_next "0" "362" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have s2 "spec_shape_at 2 362 0 = 22" { note e spec_shape_at_next "1" "362" "0"; simp_at e [s1, spec_loaded_def]; assumption }
  have s3 "spec_shape_at 3 362 0 = 5" { note e spec_shape_at_next "2" "362" "0"; simp_at e [s2, spec_loaded_def]; assumption }
  have s4 "spec_shape_at 4 362 0 = 1" { note e spec_shape_at_next "3" "362" "0"; simp_at e [s3, spec_loaded_def]; assumption }
  have a "MOD (DIV 23179 64) 1024 = 362" { simp }; have b "DIV 23179 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, s2, s3, s4, spec_loaded_def]
qed

theorem form_theorem: spec_form 1420 0 = 2 /\ spec_form 1420 1 = 1 /\ spec_form 1420 2 = 1
proof
  have s0 "spec_shape_at 0 22 0 = 22" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 22 0 = 5" { note e spec_shape_at_next "0" "22" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have s2 "spec_shape_at 2 22 0 = 1" { note e spec_shape_at_next "1" "22" "0"; simp_at e [s1, spec_loaded_def]; assumption }
  have a "MOD (DIV 1420 64) 1024 = 22" { simp }; have b "DIV 1420 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, s2, spec_loaded_def]
qed

theorem form_lemma: spec_form 1421 0 = 2 /\ spec_form 1421 1 = 1 /\ spec_form 1421 2 = 1
proof
  have s0 "spec_shape_at 0 22 0 = 22" { rewrite [spec_shape_at_0] }
  have s1 "spec_shape_at 1 22 0 = 5" { note e spec_shape_at_next "0" "22" "0"; simp_at e [s0, spec_loaded_def]; assumption }
  have s2 "spec_shape_at 2 22 0 = 1" { note e spec_shape_at_next "1" "22" "0"; simp_at e [s1, spec_loaded_def]; assumption }
  have a "MOD (DIV 1421 64) 1024 = 22" { simp }; have b "DIV 1421 65536 = 0" { simp }
  unfold [spec_form_def, spec_first_shape_def]; simp [s0, s1, s2, spec_loaded_def]
qed

