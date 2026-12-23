define readable_image R p image = permits R p (extent image);

define conforms_data (allowed:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> mach -> bool) image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    allowed R W r h ==>
    ?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\
        runs R W (Mach r z c p h nf vf) t /\ effect r h t;

define certified_data preserve_from inputs effects laws image =
  conforms_data inputs (\r h t. effects r h t /\ promises preserve_from laws r h t) image /\
  (!R W r z c p h nf vf t.
    invocation image R W r z c p h nf vf t ==> readable_image R p image ==> inputs R W r h ==>
    runs R W (Mach r z c p h nf vf) t /\ effects r h t /\ promises preserve_from laws r h t);

theorem certify_data: !inputs effects laws image preserve_from.
  (!R W r h t. inputs R W r h ==> entails (effects r h t) (promises preserve_from laws r h t)) ==>
  conforms_data inputs effects image ==>
  certified_data preserve_from inputs effects laws image
proof
  intro
  have ok "conforms_data inputs (\r h t. effects r h t /\ promises preserve_from laws r h t) image"
  { unfold_at h1 [entails_def]; unfold_at h2 [conforms_data_def]; unfold [conforms_data_def]; intro
    obtain "?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\ runs R W (Mach r z c p h nf vf) t /\ effects r h t"
    { apply h2 >> assumption }
    exists "t"; conjs >> { assumption | { apply h1 "R" "W" >> assumption } } }
  unfold [certified_data_def]; split { assumption }
  intro; unfold_at h3 [invocation_def]; unfold_at ok [conforms_data_def]
  obtain "?u. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ effects r h u /\ promises preserve_from laws r h u"
  { apply h12 >> assumption }
  have done "step u (within p (p + extent image) (fetch h)) R W = u"
  { have observed_result "promises preserve_from laws r h u" { assumption }
    unfold_at observed_result [promises_def]
    apply return_stops "u" "r" "v" "m" "preserve_from" >> assumption }
  have same "t = u" { apply unique_stop "within p (p + extent image) (fetch h)" "R" "W" "Mach r z c p h nf vf" >> assumption }
  rewrite [same]; conjs >> assumption
qed

theorem returns_weaken: !f R W s P Q. (!t. P t ==> Q t) ==> returns f R W s P ==> returns f R W s Q
proof
  intro; unfold_at h2 [returns_def]; unfold [returns_def]
  exists "t"; split { assumption } { apply h1; assumption }
qed

primrec every:
  (!f (k:num). every End f k <=> T) /\
  (!b x f (k:num). every (Byte b x) f k <=> f k = b /\ b < 256 /\ every x f (k + 1));

theorem every_byte: !xs f k h q. every xs f k ==> loaded xs h q ==>
  !i. i < extent xs ==> h (q + i) = f (k + i) /\ h (q + i) < 256
proof
  apply bytes_induct
  { intro; unfold_at h3 [extent_def]; have no "F" { arith }; absurd }
  { intro; unfold_at h2 [every_def]; unfold_at h3 [loaded_def]; unfold_at h4 [extent_def]
    cases "i = 0"
    { have z "i = 0" { assumption }; rewrite [z, add_zero]; split >> arith }
    { obtain "?j. i = j + 1" { exists "DIFF i 1"; diffs; arith }
      note later h1 "f" "k + 1" "h" "q + 1"
      have near "h (q + 1 + j) = f (k + 1 + j) /\ h (q + 1 + j) < 256" { apply later >> { assumption | arith } }
      have a "q + i = q + 1 + j" { arith }
      have b "k + i = k + 1 + j" { arith }
      rewrite [a, b]; assumption } }
qed

theorem table_ordinary: !xs f h q. every xs f 0 ==> loaded xs h q ==> q + extent xs < WORD ==> ordinary q (extent xs) h
proof
  intro; unfold [ordinary_def]; split { assumption }
  intro; note all every_byte "xs" "f" "0" "h" "q"
  have one "h (q + i) = f (0 + i) /\ h (q + i) < 256" { apply all >> assumption }
  cases one; assumption
qed

theorem table_permits: !R p n o m. permits R p n ==> o + m <= n ==> permits R (p + o) m
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def]; intro
  have a "p + o + i = p + (o + i)" { arith }
  rewrite [a]; apply h1; arith
qed

theorem table_apart: !W lo hi a n b m. untouched W lo hi ==> permits W b m ==> lo <= a ==> a + n <= hi ==>
  separate a n b m /\ separate b m a n
proof
  intro; unfold_at h1 [untouched_def]; unfold_at h2 [permits_def]; unfold [separate_def]
  have options "n = 0 \/ m = 0 \/ a + n <= b \/ b + m <= a"
  { cases "n = 0" { left; assumption }
    right; cases "m = 0" { left; assumption }
    right; cases "a + n <= b" { left; assumption }
    right; cases "b + m <= a" { assumption }
    cases "a <= b"
    { have bad "~W b" { apply h1 >> arith }
      have good "W (b + 0)" { apply h2; arith }
      unfold_at good [add_zero]; absurd }
    { obtain "?d. a = b + d" { exists "DIFF a b"; diffs; arith }
      have bad "~W a" { apply h1 >> arith }
      have good "W (b + d)" { apply h2; arith }
      have eq "b + d = a" { arith }
      unfold_at good [eq]; absurd } }
  split { assumption }
  { cases options { right; left; assumption } { left; assumption } { right; right; right; assumption } { right; right; left; assumption } }
qed

theorem table_power: !a b. pow2 (a + b) = pow2 a * pow2 b
proof
  apply num_induct
  { intro; simp; arith }
  { intro; have e "SUC n + b = SUC (n + b)" { arith }; rewrite [e, pow2_suc, h1]; simp [arith_mult_assoc] }
qed

theorem table_parts: !b c x q s. x = c * q + s ==> b * x = q * (b * c) + b * s
proof
  intro; rewrite [h1]
  note t arith_mult_add "b" "c * q" "s"
  note u arith_mult_assoc "b" "c" "q"
  note v arith_mult_comm "b * c" "q"
  rewrite [t, u, v]
qed

theorem table_divide: !a b c. 0 < b ==> 0 < c ==> DIV (DIV a b) c = DIV a (b * c)
proof
  intro
  note d1 div_mod "a" "b"
  note d2 div_mod "DIV a b" "c"
  have m1 "a = b * DIV a b + MOD a b /\ MOD a b < b" { apply d1; assumption }
  have m2 "DIV a b = c * DIV (DIV a b) c + MOD (DIV a b) c /\ MOD (DIV a b) c < c" { apply d2; assumption }
  have e "b * DIV a b = DIV (DIV a b) c * (b * c) + b * MOD (DIV a b) c" { apply table_parts; cases m2; assumption }
  have g "DIV a (b * c) = DIV (DIV a b) c"
  { apply arith_div "a" "b * c" "DIV (DIV a b) c" "b * MOD (DIV a b) c + MOD a b"
    { arith }
    { have l "MOD (DIV a b) c + 1 <= c" { arith }
      note t arith_le_mul "b" "MOD (DIV a b) c + 1" "c"
      have u "b * (MOD (DIV a b) c + 1) <= b * c" { apply t; assumption }
      have v "b * (MOD (DIV a b) c + 1) = b * MOD (DIV a b) c + b" { note w arith_mult_add "b" "MOD (DIV a b) c" "1"; rewrite [w]; arith }
      arith } }
  rewrite [g]
qed

define table_digit v j = MOD (DIV v (pow2 (8 * j))) 256;

theorem digit_next: !v j. table_digit v (j + 1) = table_digit (DIV v 256) j
proof
  intro; unfold [table_digit_def]
  have two "pow2 (8 * (j + 1)) = 256 * pow2 (8 * j)" {
    have e "8 * (j + 1) = 8 + 8 * j" { arith }
    have k "pow2 8 = 256" { simp [pow2_num] }
    rewrite [e, table_power, k] }
  have q "0 < pow2 (8 * j)" { apply pow2_pos }
  have r "DIV (DIV v 256) (pow2 (8 * j)) = DIV v (256 * pow2 (8 * j))" { apply table_divide { arith } { assumption } }
  rewrite [two, r]
qed

theorem digit_first: !v. table_digit v 0 = MOD v 256
proof intro; unfold [table_digit_def]; simp; have e "DIV v 1 = v" { apply arith_div "v" "1" "v" "0" >> arith }; rewrite [e] qed

theorem load_digits: !n v h a. (!j. j < n ==> h (a + j) = table_digit v j) ==> v < pow2 (8 * n) ==> load n h a = v
proof
  apply num_induct
  { intro; rewrite [load_def]; have none "pow2 (8 * 0) = 1" { simp }; have small "v < pow2 (8 * 0)" { assumption }; have one "v < 1" { have b "v < pow2 (8 * 0)" { assumption }; simp_at b; assumption }; arith }
  { intro; rewrite [load_def]
    have first "h (a + 0) = table_digit v 0" { apply h2; arith }
    unfold_at first [add_zero, digit_first]
    have rest "load n h (a + 1) = DIV v 256" {
      apply h1
      { intro; have near "h (a + (j + 1)) = table_digit v (j + 1)" { apply h2; arith }
        unfold_at near [digit_next]
        have e "a + 1 + j = a + (j + 1)" { arith }
        rewrite [e]; assumption }
      { have two "pow2 (8 * SUC n) = 256 * pow2 (8 * n)" {
          have e "8 * SUC n = 8 + 8 * n" { arith }
          have k "pow2 8 = 256" { simp [pow2_num] }
          rewrite [e, table_power, k] }
        have big "v < 256 * pow2 (8 * n)" { have b "v < pow2 (8 * SUC n)" { assumption }; unfold_at b [two]; assumption }
        note parts div_mod "v" "256"
        arith } }
    have low "h a = MOD v 256" { assumption }
    rewrite [low, rest]; note parts div_mod "v" "256"
    have both "v = 256 * DIV v 256 + MOD v 256 /\ MOD v 256 < 256" { apply parts; arith }
    arith }
qed

define stored (f:num -> num) w k =
  if MOD k w + 1 = w then DIV (f (DIV k w)) (pow2 (8 * MOD k w)) else table_digit (f (DIV k w)) (MOD k w);

theorem table_small: !a n. a < n ==> MOD a n = a
proof intro; apply arith_mod "a" "n" "0" "a" >> arith qed

theorem top_digit: !v j. DIV v (pow2 (8 * j)) < 256 ==>
  v < pow2 (8 * (j + 1)) /\ table_digit v j = DIV v (pow2 (8 * j))
proof
  intro
  have two "pow2 (8 * (j + 1)) = 256 * pow2 (8 * j)" {
    have e "8 * (j + 1) = 8 + 8 * j" { arith }
    have k "pow2 8 = 256" { simp [pow2_num] }
    rewrite [e, table_power, k] }
  have q "0 < pow2 (8 * j)" { apply pow2_pos }
  note parts div_mod "v" "pow2 (8 * j)"
  have both "v = pow2 (8 * j) * DIV v (pow2 (8 * j)) + MOD v (pow2 (8 * j)) /\ MOD v (pow2 (8 * j)) < pow2 (8 * j)" { apply parts; assumption }
  have step "DIV v (pow2 (8 * j)) + 1 <= 256" { arith }
  note grow arith_le_mul "pow2 (8 * j)" "DIV v (pow2 (8 * j)) + 1" "256"
  have wide "pow2 (8 * j) * (DIV v (pow2 (8 * j)) + 1) <= pow2 (8 * j) * 256" { apply grow; assumption }
  note spread arith_mult_add "pow2 (8 * j)" "DIV v (pow2 (8 * j))" "1"
  have flat "pow2 (8 * j) * DIV v (pow2 (8 * j)) + pow2 (8 * j) * 1 <= pow2 (8 * j) * 256" { unfold_at wide [spread]; assumption }
  split
  { rewrite [two]; arith }
  { unfold [table_digit_def]; apply table_small; assumption }
qed

theorem table_else: !(a:num) (b:num). (if F then a else b) = b
proof intro; simp qed

theorem stored_at: !f w x i j. DIV x w = i ==> MOD x w = j ==>
  stored f w (0 + x) = if j + 1 = w then DIV (f i) (pow2 (8 * j)) else table_digit (f i) j
proof
  intro; have z "0 + x = x" { arith }
  rewrite [z]; unfold [stored_def]; rewrite [h1, h2]
qed

theorem table_word: !f w n q h i. 0 < w ==>
  (!k. k < w * n ==> h (q + k) = stored f w (0 + k) /\ h (q + k) < 256) ==> i < n ==>
  load w h (q + w * i) = f i
proof
  intro
  have place "!j. j < w ==> w * i + j < w * n /\ DIV (w * i + j) w = i /\ MOD (w * i + j) w = j" {
    intro
    have more "i + 1 <= n" { arith }
    note grow arith_le_mul "w" "i + 1" "n"
    have wide "w * (i + 1) <= w * n" { apply grow; assumption }
    note spread arith_mult_add "w" "i" "1"
    note turn arith_mult_comm "i" "w"
    conjs
    { arith }
    { apply arith_div "w * i + j" "w" "i" "j" { rewrite [turn] } { assumption } }
    { apply arith_mod "w * i + j" "w" "i" "j" { rewrite [turn] } { assumption } } }
  obtain "?t. w = t + 1" { exists "DIFF w 1"; diffs; arith }
  note here place "t"
  have now "w * i + t < w * n /\ DIV (w * i + t) w = i /\ MOD (w * i + t) w = t" { apply here; arith }
  cases now
  have at "h (q + (w * i + t)) = stored f w (0 + (w * i + t)) /\ h (q + (w * i + t)) < 256" { apply h2; assumption }
  have top "t + 1 = w" { arith }
  have shape "stored f w (0 + (w * i + t)) = DIV (f i) (pow2 (8 * t))" {
    have open "stored f w (0 + (w * i + t)) = if t + 1 = w then DIV (f i) (pow2 (8 * t)) else table_digit (f i) t" { apply stored_at >> assumption }
    rewrite [open]; simp [top] }
  have high "h (q + (w * i + t)) = DIV (f i) (pow2 (8 * t)) /\ DIV (f i) (pow2 (8 * t)) < 256" { unfold_at at [shape]; split { assumption } { arith } }
  cases high
  note cap top_digit "f i" "t"
  cases cap
  have room "f i < pow2 (8 * w)" { rewrite [h4]; assumption }
  apply load_digits
  { intro
    have near "w * i + j < w * n /\ DIV (w * i + j) w = i /\ MOD (w * i + j) w = j" { apply place; assumption }
    cases near
    have each "h (q + (w * i + j)) = stored f w (0 + (w * i + j)) /\ h (q + (w * i + j)) < 256" { apply h2; assumption }
    have open "stored f w (0 + (w * i + j)) = if j + 1 = w then DIV (f i) (pow2 (8 * j)) else table_digit (f i) j" { apply stored_at >> assumption }
    unfold_at each [open]
    have line "q + w * i + j = q + (w * i + j)" { arith }
    rewrite [line]
    cases "j + 1 = w"
    { have same "j = t" { arith }; rewrite [same]; arith }
    { have no "~(j + 1 = w)" { assumption }; have got "h (q + (w * i + j)) = if j + 1 = w then DIV (f i) (pow2 (8 * j)) else table_digit (f i) j" { assumption }; rewrite [got, no, table_else] } }
  { assumption }
qed

theorem fronted: !n (low:(num -> num) -> num -> num) (bound:(num -> num) -> bool) code front entry effect outer after body.
  extent front = n ==> size code = n ==>
  (!p. aligned p ==> aligned (p + n)) ==>
  (!h p. aligned p /\ loaded front h p ==> installed code (fetch h) p) ==>
  (!r. low r 30 = r 30) ==>
  (!f R W r z c p h nf vf P. installed code f p ==> p + n < WORD ==> bound r ==>
    returns f R W (Mach (low r) z c (p + n) h nf vf) P ==>
    returns f R W (Mach r z c p h nf vf) P) ==>
  conforms entry effect body ==>
  (!R W r h. outer R W r h ==> bound r /\ entry R W (low r) h) ==>
  (!r h t. effect (low r) h t ==> after r h t) ==>
  conforms outer after (join front body)
proof
  intro; unfold_at h7 [conforms_def]; unfold [conforms_def]; rewrite [grouped_size, h1]; intro
  have parts "loaded front h p /\ loaded body h (p + extent front)" { apply grouped_load; assumption }
  unfold_at parts [h1]; apply from_returns { assumption }
  have both "bound r /\ entry R W (low r) h" { apply h8; assumption }
  cases both
  apply h6
  { apply installed_within { apply h4 >> assumption } { arith } { arith } }
  { arith }
  { assumption }
  have unchanged "untouched W (p + n) (p + n + extent body)"
  { unfold [untouched_def]; intro; unfold_at h13 [untouched_def]; apply h13 "q" >> { arith | assumption } }
  have link "low r 30 = r 30" { apply h5 }
  have outside "low r 30 < p + n \/ p + n + extent body <= low r 30"
  { rewrite [link]; cases h14 { left; arith } { right; arith } }
  obtain "?t. reaches (within (p + n) (p + n + extent body) (fetch h)) R W (Mach (low r) z c (p + n) h nf vf) t /\ runs R W (Mach (low r) z c (p + n) h nf vf) t /\ effect (low r) h t"
  { apply h7 >> { assumption | arith | { apply h3; assumption } } }
  unfold [returns_def]; exists "t"; split
  { apply widen_range "p" "p + (n + extent body)" "p + n" "p + n + extent body" >> { assumption | arith } }
  { apply h9; assumption }
qed

theorem fronted_data: !n (low:(num -> num) -> num -> num) (bound:(num -> num) -> bool) code front entry effect outer after body.
  extent front = n ==> size code = n ==>
  (!p. aligned p ==> aligned (p + n)) ==>
  (!h p. aligned p /\ loaded front h p ==> installed code (fetch h) p) ==>
  (!r. low r 30 = r 30) ==>
  (!f R W r z c p h nf vf P. installed code f p ==> p + n < WORD ==> bound r ==>
    returns f R W (Mach (low r) z c (p + n) h nf vf) P ==>
    returns f R W (Mach r z c p h nf vf) P) ==>
  conforms_data entry effect body ==>
  (!R W r h. outer R W r h ==> bound r /\ entry R W (low r) h) ==>
  (!r h t. effect (low r) h t ==> after r h t) ==>
  conforms_data outer after (join front body)
proof
  intro; unfold_at h7 [conforms_data_def]; unfold [conforms_data_def]; rewrite [grouped_size, h1]; intro
  have parts "loaded front h p /\ loaded body h (p + extent front)" { apply grouped_load; assumption }
  unfold_at parts [h1]; apply from_returns { assumption }
  have both "bound r /\ entry R W (low r) h" { apply h8; assumption }
  cases both
  apply h6
  { apply installed_within { apply h4 >> assumption } { arith } { arith } }
  { arith }
  { assumption }
  have unchanged "untouched W (p + n) (p + n + extent body)"
  { unfold [untouched_def]; intro; unfold_at h13 [untouched_def]; apply h13 "q" >> { arith | assumption } }
  have open "readable_image R (p + n) body"
  { unfold [readable_image_def, permits_def]; intro; unfold_at h14 [readable_image_def, permits_def, grouped_size, h1]
    have spot "R (p + (n + i))" { apply h14; arith }
    have same "p + n + i = p + (n + i)" { arith }
    rewrite [same]; assumption }
  have link "low r 30 = r 30" { apply h5 }
  have outside "low r 30 < p + n \/ p + n + extent body <= low r 30"
  { rewrite [link]; cases h15 { left; arith } { right; arith } }
  obtain "?t. reaches (within (p + n) (p + n + extent body) (fetch h)) R W (Mach (low r) z c (p + n) h nf vf) t /\ runs R W (Mach (low r) z c (p + n) h nf vf) t /\ effect (low r) h t"
  { apply h7 >> { assumption | arith | { apply h3; assumption } } }
  unfold [returns_def]; exists "t"; split
  { apply widen_range "p" "p + (n + extent body)" "p + n" "p + n + extent body" >> { assumption | arith } }
  { apply h9; assumption }
qed
