theorem load_hit: !h a v. v < WORD ==> load 8 (store 8 h a v) a = v
proof intro; apply load_stored; rewrite [span8_word]; assumption qed

theorem store_away: !h a v q. ~(a <= q /\ q < a + 8) ==> store 8 h a v q = h q
proof intro; apply store_outside; by_cases "q < a" { left; assumption } { right; by_cases "q < a + 8" { have y "a <= q /\ q < a + 8" { split >> arith }; absurd } { arith } } qed

theorem byte_store: !h a v q. h q < 256 ==> store 8 h a v q < 256
proof intro; apply store_tame; assumption qed

theorem load_agree: !g h a. (!x. a <= x ==> x < a + 8 ==> g x = h x) ==> load 8 g a = load 8 h a
proof intro; apply load_same; intro; apply h1 >> assumption qed

theorem load_far: !h a v q. q + 8 <= a \/ a + 8 <= q ==> load 8 (store 8 h a v) q = load 8 h q
proof intro; apply load_agree; intro; apply store_away; intro; cases h1 >> arith qed

define plot b L x = (b <= x /\ x < b + L * 131072);

define bench a D x = (a <= x + D /\ x < a + 64);

define slip b r x = (b + r * 131072 + 512 <= x /\ x < b + r * 131072 + 528);

define nest b r x = (b + r * 131072 + 32768 <= x /\ x < b + r * 131072 + 131072);

define site b L n fr a D RP WP (Rn:num -> num -> bool) (Wn:num -> num -> bool) =
  (MOD b 16 = 0 /\ b + L * 131072 < WORD /\ MOD a 16 = 0 /\ D <= a /\ 8192 <= D /\ a + 64 < WORD /\ n < WORD /\ fr < WORD /\
   word_free b L RP /\ word_free b L WP /\
   (!x. 0 < L ==> b + 256 <= x ==> x < b + 264 ==> RP x /\ WP x) /\
   (!r x. r < L ==> slip b r x \/ nest b r x ==> RP x /\ WP x) /\
   (!x. bench a D x ==> RP x /\ WP x /\ ~plot b L x) /\
   (!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x) /\
   (!i x. i < n ==> Wn i x ==> WP x) /\
   (!i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Rn k x /\ ~Wn k x));

define after_run (r:num -> num) h (Good:num -> (num -> num) -> bool) i t =
  ?s y d g na ov. t = Mach s y d (r 30) g na ov /\ (!j. 16 <= j ==> ~scratch j ==> s j = r j) /\ Good i g /\ (!x. h x < 256 ==> g x < 256);

define run_good f q n fr S (Rn:num -> num -> bool) (Wn:num -> num -> bool) (Good:num -> (num -> num) -> bool) (m0:num -> num) =
  !i R W r z c h nf vf. i < n ==> r 0 = i ==> r 1 = fr ==> MOD (r 31) 16 = 0 ==> S <= r 31 ==> r 31 + 16 < WORD ==> r 30 < WORD ==>
    (!x. Rn i x ==> R x) ==> (!x. Wn i x ==> R x /\ W x) ==>
    (!x. r 31 <= x + S ==> x < r 31 ==> R x /\ W x /\ h x < 256 /\ !k. k < n ==> ~Rn k x /\ ~Wn k x) ==>
    (!x. Rn i x \/ Wn i x ==> h x = m0 x) ==>
    returns f R W (Mach r z c q h nf vf) (after_run r h Good i);

theorem aget_small: !(r:num -> num) t v. ~(t = 31) ==> r t = v ==> v < WORD ==> aget 1 r t = v
proof intro; have m "MOD v WORD = v" { apply fits_word; assumption }; rewrite [aget_def, alim_def]; simp [h1, h2, m] qed

theorem heads_from: !f R W Goal s. returns f R W s Goal ==> heads f R W Goal s
proof intro; unfold_at h1 [returns_def]; unfold [heads_def]; exists "t"; split >> assumption qed

theorem more_steps: !f R W s t. reaches f R W s t ==> !A B. covers A R ==> covers B W ==> reaches f A B s t
proof
  apply reaches_induct
  { intro; apply reaches_rule1 }
  { intro; have ih "reaches f A B (step s f R W) t" { have g "!A B. covers A R ==> covers B W ==> reaches f A B (step s f R W) t" { assumption }; apply g >> assumption }
    by_cases "step s f R W = s" { have e "step s f R W = s" { assumption }; unfold_at ih [e]; assumption }
    { have ne "~(step s f R W = s)" { assumption }
      have q "placed_on s (memory s) = s" { apply placed_self }
      have ca "covers R R" { unfold [covers_def]; intro; assumption }; have cb "covers W W" { unfold [covers_def]; intro; assumption }
      have g1 "~(step (placed_on s (memory s)) f R W = placed_on s (memory s)) ==> step (placed_on s (memory s)) f A B = step (placed_on s (memory s)) f anywhere anywhere" { intro; apply step_grant "f" "s" "memory s" "memory s" "R" "W" >> assumption }
      have g2 "~(step (placed_on s (memory s)) f R W = placed_on s (memory s)) ==> step (placed_on s (memory s)) f R W = step (placed_on s (memory s)) f anywhere anywhere" { intro; apply step_grant "f" "s" "memory s" "memory s" "R" "W" >> assumption }
      unfold_at g1 [q]; unfold_at g2 [q]; have e1 "step s f A B = step s f anywhere anywhere" { apply h5; assumption }; have e2 "step s f R W = step s f anywhere anywhere" { apply h6; assumption }
      have e "step s f A B = step s f R W" { rewrite [e1, e2] }
      apply reaches_rule2; rewrite [e]; assumption } }
qed

theorem more_rights: !A B f R W s P. returns f A B s P ==> covers R A ==> covers W B ==> returns f R W s (\t. P t /\ !q. ~B q ==> memory t q = memory s q)
proof
  intro; unfold_at h1 [returns_def]; unfold [returns_def]; exists "t"; conjs
  { have g "!R W. covers R A ==> covers W B ==> reaches f R W s t" { apply more_steps; assumption }; apply g >> assumption }
  { assumption } { apply reaches_outside "f" "A"; assumption }
qed

define run_reads sp S (Rn:num -> num -> bool) (Wn:num -> num -> bool) i x = (Rn i x \/ Wn i x \/ sp <= x + S /\ x < sp);

define run_writes sp S (Wn:num -> num -> bool) i x = (Wn i x \/ sp <= x + S /\ x < sp);

theorem run_tight: !f q n fr S Rn Wn Good m0 i R W r z c h nf vf. run_good f q n fr S Rn Wn Good m0 ==> i < n ==> r 0 = i ==> r 1 = fr ==> MOD (r 31) 16 = 0 ==> S <= r 31 ==> r 31 + 16 < WORD ==> r 30 < WORD ==>
    (!x. Rn i x ==> R x) ==> (!x. Wn i x ==> R x /\ W x) ==>
    (!x. r 31 <= x + S ==> x < r 31 ==> R x /\ W x /\ h x < 256 /\ !k. k < n ==> ~Rn k x /\ ~Wn k x) ==>
    (!x. Rn i x \/ Wn i x ==> h x = m0 x) ==>
    returns f R W (Mach r z c q h nf vf) (\t. after_run r h Good i t /\ !x. ~run_writes (r 31) S Wn i x ==> memory t x = h x)
proof
  intro; unfold_at h1 [run_good_def]
  have a "returns f (run_reads (r 31) S Rn Wn i) (run_writes (r 31) S Wn i) (Mach r z c q h nf vf) (after_run r h Good i)"
  { apply h1 { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
    { intro; unfold [run_reads_def]; left; assumption } { intro; unfold [run_reads_def, run_writes_def]; split { right; left; assumption } { left; assumption } }
    { intro; have r "R x /\ W x /\ h x < 256 /\ !k. k < n ==> ~Rn k x /\ ~Wn k x" { apply h11 >> assumption }; cases r; unfold [run_reads_def, run_writes_def]; conjs { right; right; split >> assumption } { right; split >> assumption } { assumption } { assumption } }
    { assumption } }
  have b "returns f R W (Mach r z c q h nf vf) (\t. after_run r h Good i t /\ !x. ~run_writes (r 31) S Wn i x ==> memory t x = memory (Mach r z c q h nf vf) x)"
  { apply more_rights "run_reads (r 31) S Rn Wn i" { assumption }
    { unfold [covers_def]; intro; have k "run_reads (r 31) S Rn Wn i q'" { assumption }; unfold_at k [run_reads_def]
      have k2 "Rn i q' \/ Wn i q' \/ r 31 <= q' + S /\ q' < r 31" { assumption }; cases k2 { apply h9; assumption } { have r "R q' /\ W q'" { apply h10; assumption }; cases r; assumption } { have r "R q' /\ W q' /\ h q' < 256 /\ !k. k < n ==> ~Rn k q' /\ ~Wn k q'" { apply h11 >> assumption }; cases r; assumption } }
    { unfold [covers_def]; intro; have k "run_writes (r 31) S Wn i q'" { assumption }; unfold_at k [run_writes_def]
      have k2 "Wn i q' \/ r 31 <= q' + S /\ q' < r 31" { assumption }; cases k2 { have r "R q' /\ W q'" { apply h10; assumption }; cases r; assumption } { have r "R q' /\ W q' /\ h q' < 256 /\ !k. k < n ==> ~Rn k q' /\ ~Wn k q'" { apply h11 >> assumption }; cases r; assumption } } }
  unfold_at b [memory_def]; assumption
qed

define kid_reads b (Rn:num -> num -> bool) (Wn:num -> num -> bool) i x = (Rn i x \/ Wn i x \/ slip b i x \/ nest b i x);

define kid_writes b (Wn:num -> num -> bool) i x = (Wn i x \/ nest b i x);

define kid_state b L p (kr:num -> num -> num) act j =
  (kr j 0 = lap L j /\ kr j 1 = b + bay L j * 131072 /\ kr j 31 = b + bay L j * 131072 + 131072 /\ kr j 30 < WORD /\ act (kr j 30) = Rest);

define kid_memory b fr (Rn:num -> num -> bool) (Wn:num -> num -> bool) m0 i m =
  (load 8 m (b + i * 131072 + 512) = i /\ load 8 m (b + i * 131072 + 520) = fr /\ (!x. nest b i x ==> m x < 256) /\ (!x. Rn i x \/ Wn i x ==> m x = m0 x));

define waited act (u:mach) = (act (counter u) = Rest);

theorem sp_even: !b r. MOD b 16 = 0 ==> MOD (b + r * 131072 + 131040) 16 = 0
proof
  intro; have k "b = 16 * DIV b 16 + MOD b 16 /\ MOD b 16 < 16" { apply div_mod; arith }; cases k
  apply arith_mod "b + r * 131072 + 131040" "16" "DIV b 16 + r * 8192 + 8190" "0" >> arith
qed

theorem returns_then: !P f R W s Q. returns f R W s P ==> (!t. P t ==> returns f R W t Q) ==> returns f R W s Q
proof
  intro; unfold_at h1 [returns_def]; have r "returns f R W t Q" { apply h2; assumption }; unfold_at r [returns_def]
  unfold [returns_def]; exists "t'"; split { have g "!x. reaches f R W t x ==> reaches f R W s x" { apply reaches_trans; assumption }; apply g; assumption } { assumption }
qed

theorem kid_stores: !h o c g v q. ~(o <= q /\ q < o + 24) ==> store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) v q = h q
proof
  intro
  have e1 "store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) v q = store 8 (store 8 h o c) (o + 8) g q" { apply store_away; intro; have y "o <= q /\ q < o + 24" { split >> arith }; absurd }
  have e2 "store 8 (store 8 h o c) (o + 8) g q = store 8 h o c q" { apply store_away; intro; have y "o <= q /\ q < o + 24" { split >> arith }; absurd }
  have e3 "store 8 h o c q = h q" { apply store_away; intro; have y "o <= q /\ q < o + 24" { split >> arith }; absurd }
  rewrite [e1, e2, e3]
qed

theorem kid_words: !h o c g v. c < WORD ==> g < WORD ==> v < WORD ==> load 8 (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) v) o = c /\
  load 8 (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) v) (o + 8) = g /\ load 8 (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) v) (o + 16) = v
proof
  intro; conjs
  { have e1 "load 8 (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) v) o = load 8 (store 8 (store 8 h o c) (o + 8) g) o" { apply load_far; arith }
    have e2 "load 8 (store 8 (store 8 h o c) (o + 8) g) o = load 8 (store 8 h o c) o" { apply load_far; arith }
    have e3 "load 8 (store 8 h o c) o = c" { apply load_hit; assumption }; rewrite [e1, e2, e3] }
  { have e1 "load 8 (store 8 (store 8 (store 8 h o c) (o + 8) g) (o + 16) v) (o + 8) = load 8 (store 8 (store 8 h o c) (o + 8) g) (o + 8)" { apply load_far; arith }
    have e3 "load 8 (store 8 (store 8 h o c) (o + 8) g) (o + 8) = g" { apply load_hit; assumption }; rewrite [e1, e3] }
  { apply load_hit; assumption }
qed

theorem kid_part: !f act p b L n fr a D RP WP Rn Wn S Good m0 kr y k na ov j c i m. crew_kid f p ==> p + 288 < WORD ==> site b L n fr a D RP WP Rn Wn ==>
  run_good f (p + 288) n fr S Rn Wn Good m0 ==> S <= 98272 ==> act (p + 280) = Last 8 T 0 9 ==> f (p + 280) = Undefined ==>
  kid_state b L p kr act j ==> bay L j = i ==> lap L j = c ==> c < WORD ==> i < L ==> i < n ==> kid_memory b fr Rn Wn m0 i m ==>
  returns f (kid_reads b Rn Wn i) (kid_writes b Wn i) (Mach (UPDATE (kr j) 8 c) y k (p + 232) m na ov)
    (\t. tells_word act t (b + i * 131072 + 128) c /\ heads f nothing nothing (waited act) (pass (shed t)) /\ Good i (memory t) /\ !x. m x < 256 ==> memory t x < 256)
proof
  intro; have wv "WORD = 18446744073709551616" { simp [WORD_def] }
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]
  have ks "kid_state b L p kr act j" { assumption }; have ci "bay L j = i" { assumption }; have cc "lap L j = c" { assumption }; unfold_at ks [kid_state_def, ci, cc]
  have km "kid_memory b fr Rn Wn m0 i m" { assumption }; unfold_at km [kid_memory_def]
  have k0 "kr j 0 = c" { assumption }; have k1 "kr j 1 = b + i * 131072" { assumption }; have k31 "kr j 31 = b + i * 131072 + 131072" { assumption }
  have bt "kr j 30 < WORD" { assumption }
  have up "b + i * 131072 + 131072 < WORD" { arith }
  have even "MOD (b + i * 131072 + 131040) 16 = 0" { apply sp_even; assumption }
  have sf "!x. slip b i x \/ nest b i x ==> RP x /\ WP x" { intro; have g "!r x. r < L ==> slip b r x \/ nest b r x ==> RP x /\ WP x" { assumption }; apply g "i" >> assumption }
  have apart "!x. Rn i x \/ Wn i x ==> ~plot b L x" { intro; have g "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }; have r "RP x /\ ~plot b L x /\ ~bench a D x" { apply g "i" >> assumption }; cases r; absurd }
  have away2 "!k x. k < n ==> b + i * 131072 <= x ==> x < b + i * 131072 + 131072 ==> ~Rn k x /\ ~Wn k x"
  { intro; have pl "plot b L x" { unfold [plot_def]; split >> arith }; have g "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }
    split { intro; have r "RP x /\ ~plot b L x /\ ~bench a D x" { apply g "k" { assumption } { left; assumption } }; cases r; absurd } { intro; have r "RP x /\ ~plot b L x /\ ~bench a D x" { apply g "k" { assumption } { right; assumption } }; cases r; absurd } }
  have away1 "!x. b + i * 131072 <= x ==> x < b + i * 131072 + 131072 ==> ~Rn i x /\ ~Wn i x"
  { intro; have pl "plot b L x" { unfold [plot_def]; split >> arith }
    split { intro; have no "~plot b L x" { apply apart; left; assumption }; absurd } { intro; have no "~plot b L x" { apply apart; right; assumption }; absurd } }
  have words "load 8 (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) (b + i * 131072 + 131040) = c /\ load 8 (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) (b + i * 131072 + 131040 + 8) = b + i * 131072 /\ load 8 (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) (b + i * 131072 + 131040 + 16) = kr j 30"
  { apply kid_words { assumption } { arith } { assumption } }
  have far "!x. ~(b + i * 131072 + 131040 <= x /\ x < b + i * 131072 + 131040 + 24) ==> store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30) x = m x" { intro; apply kid_stores; assumption }
  apply kid_open "p" "c" "b + i * 131072" "b + i * 131072 + 131040" "i" "fr" "kr j 30" { assumption } { assumption } { simp [put_apply] } { simp [put_apply]; assumption } { assumption } { simp [put_apply]; assumption } { simp [put_apply] } { simp [put_apply, k31]; arith } { assumption } { arith } { arith }
  { unfold [able_def]; intro; unfold [kid_writes_def, nest_def]; right; split >> arith }
  { unfold [able_def]; intro; unfold [kid_reads_def, slip_def]; right; right; left; split >> arith }
  { have e "load 8 (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) (b + i * 131072 + 512) = load 8 m (b + i * 131072 + 512)" { apply load_agree; intro; apply far; intro; arith }; rewrite [e]; assumption }
  { have e "load 8 (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) (b + i * 131072 + 520) = load 8 m (b + i * 131072 + 520)" { apply load_agree; intro; apply far; intro; arith }; rewrite [e]; assumption }
  { arith } { assumption }
  intro
  have o31 "s 31 = b + i * 131072 + 131040" { assumption }; have o30 "s 30 = p + 264" { assumption }
  apply returns_then "\t. after_run s (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) Good i t /\ !x. ~run_writes (s 31) S Wn i x ==> memory t x = (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) x"
  { apply run_tight "f" "p + 288" "n" "fr" "S" "Rn" "Wn" "Good" "m0" { assumption } { assumption } { assumption } { assumption } { rewrite [o31]; assumption } { rewrite [o31]; arith } { rewrite [o31]; arith } { rewrite [o30]; arith }
    { intro; unfold [kid_reads_def]; left; assumption } { intro; split { unfold [kid_reads_def]; right; left; assumption } { unfold [kid_writes_def]; left; assumption } }
    { intro; have l1 "s 31 <= x + S" { assumption }; have l2 "x < s 31" { assumption }; unfold_at l1 [o31]; unfold_at l2 [o31]
      have ne "nest b i x" { unfold [nest_def]; split >> arith }
      have aw "~Rn i x /\ ~Wn i x" { apply away1 >> arith }; cases aw
      conjs { unfold [kid_reads_def]; right; right; right; assumption } { unfold [kid_writes_def]; right; assumption }
      { have e "store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30) x = m x" { apply far; intro; arith }; rewrite [e]; have g2 "!x. nest b i x ==> m x < 256" { assumption }; apply g2; assumption }
      { intro; apply away2 >> { assumption | arith } } }
    { intro; have e "store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30) x = m x"
      { apply far; intro; have aw "~Rn i x /\ ~Wn i x" { apply away1 >> arith }; cases aw; have two "Rn i x \/ Wn i x" { assumption }; cases two >> absurd }
      rewrite [e]; have g2 "!x. Rn i x \/ Wn i x ==> m x = m0 x" { assumption }; apply g2; assumption } }
  intro; have ar "after_run s (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) Good i t" { assumption }; unfold_at ar [after_run_def]
  have te "t = Mach s' y d (s 30) g na ov" { assumption }
  have sm "!x. ~run_writes (s 31) S Wn i x ==> memory t x = (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) x" { assumption }; unfold_at sm [te, memory_def, o31]
  have sm2 "!x. b + i * 131072 + 131040 <= x ==> x < b + i * 131072 + 131040 + 32 ==> g x = (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) x"
  { intro; have z "!x. ~run_writes (b + i * 131072 + 131040) S Wn i x ==> g x = (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) x" { assumption }; apply z; unfold [run_writes_def]; intro
    have aw "~Rn i x /\ ~Wn i x" { apply away1 >> arith }; cases aw; have two "Wn i x \/ b + i * 131072 + 131040 <= x + S /\ x < b + i * 131072 + 131040" { assumption }; cases two { absurd } { arith } }
  have keep "!j. 16 <= j ==> ~scratch j ==> s' j = s j" { assumption }
  have n31 "s' 31 = b + i * 131072 + 131040" { have q "s' 31 = s 31" { apply keep { arith } { simp [scratch_def] } }; rewrite [q]; assumption }
  rewrite [te, o30]
  apply kid_close "p" "c" "b + i * 131072" "b + i * 131072 + 131040" "kr j 30" { assumption } { assumption } { assumption } { assumption } { arith } { arith } { assumption }
  { unfold [able_def]; intro; unfold [kid_reads_def, nest_def]; right; right; right; split >> arith }
  { have e "load 8 g (b + i * 131072 + 131040) = load 8 (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) (b + i * 131072 + 131040)" { apply load_agree; intro; apply sm2 >> arith }; rewrite [e]; cases words; assumption }
  { have e "load 8 g (b + i * 131072 + 131040 + 8) = load 8 (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) (b + i * 131072 + 131040 + 8)" { apply load_agree; intro; apply sm2 >> arith }; rewrite [e]; cases words; assumption }
  { have e "load 8 g (b + i * 131072 + 131040 + 16) = load 8 (store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30)) (b + i * 131072 + 131040 + 16)" { apply load_agree; intro; apply sm2 >> arith }; rewrite [e]; cases words; assumption }
  intro; have tw "tells_word act (Mach s'' y d (p + 280) g na ov) (b + i * 131072 + 128) c"
  { unfold [tells_word_def]; exists "0"; exists "9"; rewrite [counter_def, bank_def]; conjs { assumption } { assumption } { apply aget_small { arith } { assumption } { assumption } } }
  have hd "heads f nothing nothing (waited act) (pass (shed (Mach s'' y d (p + 280) g na ov)))"
  { have ck "crew_kid f p" { assumption }; unfold_at ck [crew_kid_def]; have sh "pass (shed (Mach s'' y d (p + 280) g na ov)) = Mach s'' y d (WADD (p + 280) 4) (\q. 0) na ov" { simp [shed_def, pass_def] }; rewrite [sh]; have q "WADD (p + 280) 4 = p + 284" { apply wadd_small >> arith }; rewrite [q]
    apply heads_from; apply do_ret "kr j 30" { assumption } { assumption } { apply leave; unfold [waited_def]; rewrite [counter_def]; assumption } }
  have gd "Good i (memory (Mach s'' y d (p + 280) g na ov))" { rewrite [memory_def]; assumption }
  have by "!x. m x < 256 ==> memory (Mach s'' y d (p + 280) g na ov) x < 256"
  { intro; rewrite [memory_def]; have q "!x. store 8 (store 8 (store 8 m (b + i * 131072 + 131040) c) (b + i * 131072 + 131040 + 8) (b + i * 131072)) (b + i * 131072 + 131040 + 16) (kr j 30) x < 256 ==> g x < 256" { assumption }; apply q; apply byte_store; apply byte_store; apply byte_store; assumption }
  apply leave; conjs >> assumption
qed
