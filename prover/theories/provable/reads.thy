define points k j c = (k = 1 /\ (j = 1 \/ j = 2) /\ c = 1 \/ k = 2 /\ (j = 1 /\ c = 2 \/ j = 2 /\ c = 1) \/ 3 <= k /\ k <= 5 /\ j = 2 /\ c = 2 \/
  k = 7 /\ 2 <= j /\ c = 2 \/ k = 10 /\ j = 2 /\ c = 1 \/ k = 11 /\ j = 5 /\ c = 1 \/ (k = 12 \/ k = 13) /\ j = 3 /\ c = 1);

define world m b z d e y n h a u w v g t c =
  (clean h a u /\ t <= u /\ (!x. x < t ==> spec_sworn m b z d e y n h a u w v g x = 1) /\ sane m b z c /\ n <= c /\ c <= n /\ n * 8 <= z /\ spec_fixed_words 7 w v g = 1 /\ opens (text h a u) 17008 /\
    1 < n /\ nodes m b z 1 0 = 8 /\ (!x. x < t ==> starts (text h a u) x ==> line_kind h a u x = 7 ==> spec_arg_in h a u w v g x 1 = 0 \/ spec_arg_in h a u w v g x 1 = 12 ==> spec_ended h a u x 1 = 1) /\ (!p e f. spec_named h a u p w v g e = 1 ==> spec_named h a u p w v g f = 1 ==> e = f) /\
    (!k i. k < 7 ==> i < spec_fixed_size k ==> 32 < spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) /\ spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) < 256) /\
    (!x j c. x < t ==> starts (text h a u) x ==> points (line_kind h a u x) j c ==> number_at (text h a u) x j (spec_ref_in h a u x j) ==> spec_ref_in h a u x j < spec_tally_in x h a u c) /\ g < 4294967296 /\ opens (text h a u) 0 /\ !x. x < t ==> starts (text h a u) x ==> line_kind h a u x = 7 ==> spec_arg_in h a u w v g x 1 = 30 ==> ~(spec_ended h a u x 1 = 1));

theorem one_if: !p. ~((if p then 1 else 0) = 0) ==> p
proof intro; by_cases "p:bool" { assumption } simp_at h1 [h2]; absurd qed

theorem sworn_clean: !m b z d e y n h a u w v g x. spec_sworn m b z d e y n h a u w v g x = 1 ==> spec_clean h a u w v g x = 1 /\ (spec_def_line h a u x = 1 ==> spec_defined m b z d e y n h a u w v g x = 1) /\ (spec_sort_line h a u x = 1 ==> spec_declared m b z d e y n h a u w v g x = 1)
proof
  intro; simp_at h1 [spec_sworn_def, spec_both_sworn_def, yes]
  have sd "spec_def_sworn m b z d e y n h a u w v g x = 1" { assumption }; have ss "spec_sort_sworn m b z d e y n h a u w v g x = 1" { assumption }
  conjs { assumption }
  { intro; have ld "spec_def_line h a u x = 1" { assumption }; by_cases "spec_defined m b z d e y n h a u w v g x = 1" { assumption } simp_at sd [spec_def_sworn_def, ld, h5]; absurd }
  intro; have ld "spec_sort_line h a u x = 1" { assumption }; by_cases "spec_declared m b z d e y n h a u w v g x = 1" { assumption } simp_at ss [spec_sort_sworn_def, ld, h5]; absurd
qed

theorem code_begin: kind_of 422608071022 = 8
proof simp [kind_of_def, code_422608071022] qed

theorem kind_header: kind_of 2073343602477354462516 = 8
proof simp [kind_of_def, code_head] qed

theorem key_is: !w h a u p. sound_word w ==> (!i. text h a u i < 256) ==> p <= u ==> says w (text h a u) p ==> spec_key h a u p = heavy w 0
proof intro; note q key_says "w" "h" "a" "u" "p"; have r "says w (text h a u) p <=> spec_key h a u p = heavy w 0" { apply q; conjs >> assumption }; simp_at r [h4]; assumption qed

theorem key_back: !w h a u p. sound_word w ==> (!i. text h a u i < 256) ==> p <= u ==> spec_key h a u p = heavy w 0 ==> says w (text h a u) p
proof intro; note q key_says "w" "h" "a" "u" "p"; have r "says w (text h a u) p <=> spec_key h a u p = heavy w 0" { apply q; conjs >> assumption }; rewrite [r]; assumption qed

theorem opens_kind: !h a u x. clean h a u ==> x <= u ==> opens (text h a u) x ==> line_kind h a u x = 8
proof
  intro; unfold_at h1 [clean_def]; unfold_at h3 [opens_def]; unfold [line_kind_def]; cases h4
  { have k "spec_key h a u x = heavy (Byte 98 (Byte 101 (Byte 103 (Byte 105 (Byte 110 End))))) 0" { apply key_is { simp [sound_word_def] } { assumption } { assumption } { assumption } }
    simp_at k [heavy_def]; rewrite [h5, code_begin] }
  have k "spec_key h a u x = heavy (Byte 112 (Byte 101 (Byte 108 (Byte 45 (Byte 104 (Byte 111 (Byte 108 (Byte 45 (Byte 52 End))))))))) 0" { apply key_is { simp [sound_word_def] } { assumption } { assumption } { assumption } }
  simp_at k [heavy_def]; rewrite [h5, kind_header]
qed

theorem head_says: !h a u x. spec_head_line h a u x = 1 ==> says (Byte 112 (Byte 101 (Byte 108 (Byte 45 (Byte 104 (Byte 111 (Byte 108 (Byte 45 (Byte 52 End))))))))) (text h a u) x
proof
  intro; simp_at h1 [spec_head_line_def, yes]
  have b0 "(text h a u) (x) = 112" { apply byte_here; assumption }
  have e1 "x + 0 + 1 = x + 1" { arith }
  have b1 "(text h a u) (x + 1) = 101" { apply byte_here; have z "x + 1 + 1 = x + 2" { arith }; rewrite [z]; assumption }
  have e2 "x + 1 + 1 = x + 2" { arith }
  have b2 "(text h a u) (x + 2) = 108" { apply byte_here; have z "x + 2 + 1 = x + 3" { arith }; rewrite [z]; assumption }
  have e3 "x + 2 + 1 = x + 3" { arith }
  have b3 "(text h a u) (x + 3) = 45" { apply byte_here; have z "x + 3 + 1 = x + 4" { arith }; rewrite [z]; assumption }
  have e4 "x + 3 + 1 = x + 4" { arith }
  have b4 "(text h a u) (x + 4) = 104" { apply byte_here; have z "x + 4 + 1 = x + 5" { arith }; rewrite [z]; assumption }
  have e5 "x + 4 + 1 = x + 5" { arith }
  have b5 "(text h a u) (x + 5) = 111" { apply byte_here; have z "x + 5 + 1 = x + 6" { arith }; rewrite [z]; assumption }
  have e6 "x + 5 + 1 = x + 6" { arith }
  have b6 "(text h a u) (x + 6) = 108" { apply byte_here; have z "x + 6 + 1 = x + 7" { arith }; rewrite [z]; assumption }
  have e7 "x + 6 + 1 = x + 7" { arith }
  have b7 "(text h a u) (x + 7) = 45" { apply byte_here; have z "x + 7 + 1 = x + 8" { arith }; rewrite [z]; assumption }
  have e8 "x + 7 + 1 = x + 8" { arith }
  have b8 "(text h a u) (x + 8) = 52" { apply byte_here; have z "x + 8 + 1 = x + 9" { arith }; rewrite [z]; assumption }
  have e9 "x + 8 + 1 = x + 9" { arith }
  have b9 "(text h a u) (x + 9) = 10" { apply byte_here; have z "x + 9 + 1 = x + 10" { arith }; rewrite [z]; assumption }
  unfold [says_def]; simp [e2, e3, e4, e5, e6, e7, e8, e9, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
qed

theorem line_clean: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> spec_clean h a u w v g x = 1
proof intro; unfold_at h1 [world_def]; note k sworn_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "x"; have s "spec_sworn m b z d e y n h a u w v g x = 1" { apply h4; assumption }; have q "spec_clean h a u w v g x = 1 /\ (spec_def_line h a u x = 1 ==> spec_defined m b z d e y n h a u w v g x = 1) /\ (spec_sort_line h a u x = 1 ==> spec_declared m b z d e y n h a u w v g x = 1)" { apply k; assumption }; cases q; assumption qed

theorem line_read: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> spec_head_line h a u x = 1 \/ ~(spec_code (spec_key h a u x) = 0) /\ spec_spelled h a u x = 1
proof
  intro; have k "spec_clean h a u w v g x = 1" { apply line_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  simp_at k [spec_clean_def, yes]; have r "spec_read_line h a u x = 1" { assumption }; unfold_at r [spec_read_line_def]
  have f "spec_fresh_line h a u x = 1" { rewrite [starts_fresh]; simp [h3] }
  by_cases "spec_head_line h a u x = 1" { left; assumption }
  right; by_cases "spec_code (spec_key h a u x) = 0" { simp_at h6 [f, h7, h8]; absurd }
  simp_at h6 [f, h7, h8, yes]; conjs >> assumption
qed

theorem world_clean: !m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> clean h a u /\ t <= u /\ opens (text h a u) 17008
proof intro; unfold_at h1 [world_def]; conjs >> assumption qed

theorem world_known: !m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> kinds_known h a u t
proof
  intro; have wc "clean h a u /\ t <= u /\ opens (text h a u) 17008" { apply world_clean "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }; cases wc
  unfold [kinds_known_def]; conjs { assumption } { assumption }
  intro; split
  { intro; have r "spec_head_line h a u x = 1 \/ ~(spec_code (spec_key h a u x) = 0) /\ spec_spelled h a u x = 1" { apply line_read "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
    unfold [opens_def]; conjs { assumption }; cases r { right; apply head_says; assumption }
    left; unfold_at h7 [line_kind_def]; note o kind_open "spec_key h a u x"; cases o { absurd }
    unfold_at h2 [clean_def]; apply key_back { simp [sound_word_def] } { assumption } { arith } { simp [heavy_def]; assumption } }
  intro; apply opens_kind >> { assumption | arith }
qed

theorem line_spelled: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> ~(line_kind h a u x = 8) ==>
  rightly h a u x (spec_count u h a u x 0) /\ spec_arity_ok (line_kind h a u x) (spec_count u h a u x 0) = 1
proof
  intro; have r "spec_head_line h a u x = 1 \/ ~(spec_code (spec_key h a u x) = 0) /\ spec_spelled h a u x = 1" { apply line_read "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have k "kinds_known h a u t" { apply world_known "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c"; assumption }
  cases r
  { have o "opens (text h a u) x" { unfold [opens_def]; conjs { assumption } { right; apply head_says; assumption } }
    unfold_at k [kinds_known_def]; have kk "line_kind h a u x = 8 <=> opens (text h a u) x" { apply h8 >> assumption }; simp_at kk [o]; absurd }
  note s spelled_right "h" "a" "u" "x"; simp_at s [kind_in_is]; conjs >> assumption
qed

theorem w_sworn: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> spec_sworn m b z d e y n h a u w v g x = 1
proof intro; unfold_at h1 [world_def]; apply h4; assumption qed

theorem w_empty: !m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> 1 < n /\ nodes m b z 1 0 = 8
proof intro; unfold_at h1 [world_def]; conjs >> assumption qed

theorem w_plain: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 7 ==> spec_arg_in h a u w v g x 1 = 0 \/ spec_arg_in h a u w v g x 1 = 12 ==> spec_ended h a u x 1 = 1
proof intro; unfold_at h1 [world_def]; apply h16 "x" >> assumption qed

theorem w_single: !m b z d e y n h a u w v g t c p r f. world m b z d e y n h a u w v g t c ==> spec_named h a u p w v g r = 1 ==> spec_named h a u p w v g f = 1 ==> r = f
proof intro; unfold_at h1 [world_def]; apply h15 "p" >> assumption qed

theorem w_small: !m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> g < 4294967296
proof intro; unfold_at h1 [world_def]; assumption qed

theorem w_zero: !m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> opens (text h a u) 0
proof intro; unfold_at h1 [world_def]; assumption qed

theorem w_fixed: !m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> spec_fixed_words 7 w v g = 1
proof intro; unfold_at h1 [world_def]; assumption qed

theorem w_letters: !m b z d e y n h a u w v g t c k i. world m b z d e y n h a u w v g t c ==> k < 7 ==> i < spec_fixed_size k ==> 32 < spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) /\ spec_prior w v g (spec_begins_at w v g (spec_fixed_place k) + (i + 1)) < 256
proof intro; unfold_at h1 [world_def]; apply h16 >> assumption qed

theorem w_refs: !m b z d e y n h a u w v g t c x j r. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> points (line_kind h a u x) j r ==> number_at (text h a u) x j (spec_ref_in h a u x j) ==> spec_ref_in h a u x j < spec_tally_in x h a u r
proof intro; unfold_at h1 [world_def]; apply h19 >> assumption qed

theorem w_three: !m b z d e y n h a u w v g t c x. world m b z d e y n h a u w v g t c ==> x < t ==> starts (text h a u) x ==> line_kind h a u x = 7 ==> spec_arg_in h a u w v g x 1 = 30 ==> ~(spec_ended h a u x 1 = 1)
proof intro; unfold_at h1 [world_def]; note ee h23 "x"; absurd qed
