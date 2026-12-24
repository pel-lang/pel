theorem filed_link: !(r:num -> num). filed r ==> r 15 < WORD
proof intro; unfold_at h1 [filed_def]; have y "!j. 15 <= j ==> j <= 23 ==> (r:num -> num) j < WORD" { assumption }; apply y >> arith qed

theorem picked_at: !(s:num -> num) (r:num -> num) m j a b. (!j. j < m ==> arg s (j + 1) = arg r (j + 2)) ==> j < m ==> a = j + 1 ==> b = j + 2 ==> arg s a = arg r b
proof intro; rewrite [h3, h4]; apply h1; assumption qed

theorem aligned_on: !p k. aligned p ==> MOD k 4 = 0 ==> aligned (p + k)
proof
  intro; unfold_at h1 [aligned_def]; cases h1; unfold [aligned_def]; have b "k = 4 * DIV k 4 + MOD k 4 /\ MOD k 4 < 4" { apply div_mod; arith }; cases b
  exists "k' + DIV k 4"; arith
qed

define cellar (s:num -> num) S = byte_in (DIFF (s 31) S) S;

define opened (P:num -> bool) a n lo hi = !x. byte_in a n x ==> lo <= x ==> x < hi ==> P x;

theorem opened_window: !(P:num -> bool) a n lo hi b k. opened P a n lo hi ==> a <= b ==> b + k <= a + n ==> lo <= b ==> b + k <= hi ==> permits P b k
proof intro; unfold_at h1 [opened_def]; unfold [permits_def]; intro; apply h1 { unfold [byte_in_def]; split >> arith } { arith } { arith } qed

define piece_ends A (Fact:num -> (num -> num) -> bool) l (s:num -> num) t =
  ?v m g u a b c d. t = Mach u a b (s 30) (veil A g m) c d /\ u 0 = v /\ v < WORD /\ Fact v m /\ (!j. 16 <= j ==> ~scratch j ==> u j = s j) /\ tame A g /\ (!x. (l:num -> num) x < 256 ==> m x < 256);

define piece_sees (Rs:num -> bool) (Wi:num -> bool) s S x = (Rs x \/ Wi x \/ cellar s S x);

define piece_sets (Wi:num -> bool) s S x = (Wi x \/ cellar s S x);

theorem piece_from: !f q m n S Rs Wp Os Fact (r:num -> num) (g:num -> num) l. fact_local n (always Rs) Wp Fact ==> (!i x. i < n ==> Wp i x ==> Os x) ==>
  (!x. Rs x ==> g x = l x) ==> (!x. Os x ==> g x = l x) ==>
  (!i R W s z c G nf vf. i < n ==> s 0 = i ==> (!j. j < m ==> arg s (j + 1) = arg r (j + 2)) ==> s 30 < WORD ==>
    roomy (cellar s S) R W (s 31) S ==> tame (cellar s S) G ==> (!x. Rs x ==> R x /\ ~cellar s S x) ==> (!x. Os x ==> ~cellar s S x) ==> (!x. Wp i x ==> R x /\ W x) ==>
    returns f R W (Mach s z c q (veil (cellar s S) G l) nf vf) (piece_ends (cellar s S) (Fact i) l s)) ==>
  piece_good f q m n S (always Rs) (owns n Wp Os) Fact (arg r) g
proof
  intro; unfold [piece_good_def]; intro
  have sp "S <= r' 31" { assumption }; have d "r' 31 = S + DIFF (r' 31) S" { apply arith_diff_ge; assumption }
  have st "!x. r' 31 <= x + S ==> x < r' 31 ==> R x /\ W x /\ h x < 256 /\ !k. k < n ==> ~always Rs k x /\ ~owns n Wp Os k x" { assumption }
  have bl "!x. cellar r' S x ==> R x /\ W x /\ h x < 256 /\ ~Rs x /\ ~Os x"
  { intro; have b "cellar r' S x" { assumption }; unfold_at b [cellar_def, byte_in_def]; have y "R x /\ W x /\ h x < 256 /\ !k. k < n ==> ~always Rs k x /\ ~owns n Wp Os k x" { apply st >> arith }; cases y
    have g1 "!k. k < n ==> ~always Rs k x /\ ~owns n Wp Os k x" { assumption }; have a1 "~always Rs i x /\ ~owns n Wp Os i x" { apply g1; assumption }; unfold_at a1 [always_def]; conjs { assumption } { assumption } { assumption } { assumption }
    { intro; obtain "?k. k < n /\ owns n Wp Os k x" { apply owns_all { arith } { assumption } }; have a2 "~always Rs k x /\ ~owns n Wp Os k x" { apply g1; assumption }; cases a2; absurd } }
  have mw "!x. Wp i x ==> owns n Wp Os i x" { intro; unfold [owns_def]; left; assumption }; have wo "!x. Wp i x ==> Os x" { intro; have y "!i x. i < n ==> Wp i x ==> Os x" { assumption }; apply y "i" >> assumption }
  have rr "!x. Rs x ==> R x" { intro; have y "!x. always Rs i x ==> R x" { assumption }; apply y; unfold [always_def]; assumption }
  have ww "!x. Wp i x ==> R x /\ W x" { intro; have y "!x. owns n Wp Os i x ==> R x /\ W x" { assumption }; apply y; apply mw; assumption }
  have same "!x. always Rs i x \/ owns n Wp Os i x ==> h x = g x" { assumption }
  have hl "!x. Rs x ==> h x = l x" { intro; have a "h x = g x" { apply same; left; unfold [always_def]; assumption }; have b "g x = l x" { have y "!x. Rs x ==> g x = l x" { assumption }; apply y; assumption }; rewrite [a, b] }
  have hw "!x. Wp i x ==> h x = l x" { intro; have a "h x = g x" { apply same; right; apply mw; assumption }; have b "g x = l x" { have y "!x. Os x ==> g x = l x" { assumption }; apply y; apply wo; assumption }; rewrite [a, b] }
  have go "returns f (piece_sees Rs (Wp i) r' S) (piece_sets (Wp i) r' S) (Mach r' z c q (veil (cellar r' S) h l) nf vf) (piece_ends (cellar r' S) (Fact i) l r')"
  { apply h5 "i" { assumption } { assumption } { assumption } { assumption }
    { unfold [roomy_def]; conjs { assumption } { arith } { assumption } { unfold [usable_def]; intro; have b "cellar r' S x" { unfold [cellar_def, byte_in_def]; split >> assumption }; conjs { assumption } { unfold [piece_sees_def]; right; right; assumption } { unfold [piece_sets_def]; right; assumption } } }
    { unfold [tame_def]; intro; have y "R x /\ W x /\ h x < 256 /\ ~Rs x /\ ~Os x" { apply bl; assumption }; cases y; assumption }
    { intro; split { unfold [piece_sees_def]; left; assumption } { intro; have y "R x /\ W x /\ h x < 256 /\ ~Rs x /\ ~Os x" { apply bl; assumption }; cases y; absurd } }
    { intro; intro; have y "R x /\ W x /\ h x < 256 /\ ~Rs x /\ ~Os x" { apply bl; assumption }; cases y; absurd }
    { intro; split { unfold [piece_sees_def]; right; left; assumption } { unfold [piece_sets_def]; left; assumption } } }
  unfold_at go [returns_def]
  have pe "piece_ends (cellar r' S) (Fact i) l r' t" { assumption }; unfold_at pe [piece_ends_def]
  have cr "covers R (piece_sees Rs (Wp i) r' S)" { unfold [covers_def]; intro; have k "piece_sees Rs (Wp i) r' S q'" { assumption }; unfold_at k [piece_sees_def]; have k2 "Rs q' \/ Wp i q' \/ cellar r' S q'" { assumption }; cases k2 { apply rr; assumption } { have y "R q' /\ W q'" { apply ww; assumption }; cases y; assumption } { have y "R q' /\ W q' /\ h q' < 256 /\ ~Rs q' /\ ~Os q'" { apply bl; assumption }; cases y; assumption } }
  have cw "covers W (piece_sets (Wp i) r' S)" { unfold [covers_def]; intro; have k "piece_sets (Wp i) r' S q'" { assumption }; unfold_at k [piece_sets_def]; have k2 "Wp i q' \/ cellar r' S q'" { assumption }; cases k2 { have y "R q' /\ W q'" { apply ww; assumption }; cases y; assumption } { have y "R q' /\ W q' /\ h q' < 256 /\ ~Rs q' /\ ~Os q'" { apply bl; assumption }; cases y; assumption } }
  obtain "?v. reaches f (piece_sees Rs (Wp i) r' S) (piece_sets (Wp i) r' S) (Mach r' z c q h nf vf) v /\ alike (piece_sees Rs (Wp i) r' S) v t"
  { apply reaches_apart "f" "piece_sees Rs (Wp i) r' S" "piece_sets (Wp i) r' S" "Mach r' z c q (veil (cellar r' S) h l) nf vf" { assumption } { apply covers_same }
    unfold [alike_def, shed_def, memory_def]; split { simp }
    { intro; have k "piece_sees Rs (Wp i) r' S q'" { assumption }; unfold_at k [piece_sees_def]; have k2 "Rs q' \/ Wp i q' \/ cellar r' S q'" { assumption }; by_cases "cellar r' S q'" { have e "veil (cellar r' S) h l q' = h q'" { apply veil_in; assumption }; rewrite [e] }
      { have e "veil (cellar r' S) h l q' = l q'" { apply veil_out; assumption }; rewrite [e]; cases k2 { apply hl; assumption } { apply hw; assumption } { absurd } } } }
  have out "!q'. ~piece_sets (Wp i) r' S q' ==> memory v' q' = memory (Mach r' z c q h nf vf) q'" { apply reaches_outside "f" "piece_sees Rs (Wp i) r' S"; assumption }
  have calm "!q'. ~piece_sets (Wp i) r' S q' ==> memory v' q' = h q'" { intro; have y "memory v' q' = memory (Mach r' z c q h nf vf) q'" { apply out; assumption }; unfold_at y [memory_def]; assumption }
  have al "alike (piece_sees Rs (Wp i) r' S) v' t" { assumption }; unfold_at al [alike_def]
  have et "t = Mach u a b (r' 30) (veil (cellar r' S) g' m') c' d" { assumption }
  have sh "shed v' = shed t" { assumption }; have eq "!q. piece_sees Rs (Wp i) r' S q ==> memory v' q = memory t q" { assumption }
  have back "v' = Mach u a b (r' 30) (memory v') c' d" { have p "placed_on t (memory v') = v'" { apply placed_same; rewrite [sh] }; have q "placed_on t (memory v') = Mach u a b (r' 30) (memory v') c' d" { rewrite [et, placed_on_def] }; unfold_at q [p]; assumption }
  have told "!q. Rs q \/ Wp i q ==> memory v' q = m' q"
  { intro; have two "Rs q' \/ Wp i q'" { assumption }; have nc "~cellar r' S q'" { intro; have y "R q' /\ W q' /\ h q' < 256 /\ ~Rs q' /\ ~Os q'" { apply bl; assumption }; cases y; cases two { absurd } { have o "Os q'" { apply wo; assumption }; absurd } }
    have e1 "memory v' q' = memory t q'" { apply eq; unfold [piece_sees_def]; cases two { left; assumption } { right; left; assumption } }; have e2 "memory t q' = m' q'" { rewrite [et, memory_def]; apply veil_out; assumption }; rewrite [e1, e2] }
  unfold [returns_def]; exists "v'"; conjs
  { apply more_steps "f" "piece_sees Rs (Wp i) r' S" "piece_sets (Wp i) r' S" >> assumption }
  { unfold [piece_after_def]; exists "u"; exists "a"; exists "b"; exists "memory v'"; exists "c'"; exists "d"; have e0 "u 0 = v" { assumption }; conjs { assumption } { assumption } { rewrite [e0]; assumption }
    { rewrite [e0]; have fl "fact_local n (always Rs) Wp Fact" { assumption }; unfold_at fl [fact_local_def]; have fl2 "!i v g h. i < n ==> Fact i v g ==> (!x. always Rs i x \/ Wp i x ==> h x = g x) ==> Fact i v h" { assumption }
      apply fl2 "i" "v" "m'" { assumption } { assumption } { intro; apply told; have two "always Rs i x \/ Wp i x" { assumption }; unfold_at two [always_def]; assumption } }
    { intro; apply calm; intro; have b "piece_sets (Wp i) r' S x" { assumption }; unfold_at b [piece_sets_def]; have b2 "Wp i x \/ cellar r' S x" { assumption }; cases b2 { have y "owns n Wp Os i x" { apply mw; assumption }; absurd }
      { have b3 "cellar r' S x" { assumption }; unfold_at b3 [cellar_def, byte_in_def]; have no "~(r' 31 <= x + S /\ x < r' 31)" { assumption }; have yes "r' 31 <= x + S /\ x < r' 31" { split >> arith }; absurd } }
    { intro; by_cases "piece_sets (Wp i) r' S x"
      { have b "piece_sets (Wp i) r' S x" { assumption }; unfold_at b [piece_sets_def]; have b2 "Wp i x \/ cellar r' S x" { assumption }; by_cases "cellar r' S x"
        { have ee "memory v' x = memory t x" { apply eq; unfold [piece_sees_def]; right; right; assumption }; have e1 "memory t x = g' x" { rewrite [et, memory_def]; apply veil_in; assumption }
          rewrite [ee, e1]; have tg "tame (cellar r' S) g'" { assumption }; unfold_at tg [tame_def]; have t2 "!x. cellar r' S x ==> g' x < 256" { assumption }; apply t2; assumption }
        { have wi "Wp i x" { cases b2 { assumption } { absurd } }; have ee "memory v' x = m' x" { apply told; right; assumption }; rewrite [ee]; have by "!x. l x < 256 ==> m' x < 256" { assumption }; apply by; have e "l x = h x" { have y "h x = l x" { apply hw; assumption }; rewrite [y] }; rewrite [e]; assumption } }
      { have ee "memory v' x = h x" { apply calm; assumption }; rewrite [ee]; assumption } } }
qed

theorem slice_held: !(R:num -> bool) A (Rs:num -> bool) b k. (!x. byte_in b k x ==> Rs x) ==> (!x. Rs x ==> R x /\ ~A x) ==> permits R b k /\ clear A b k
proof
  intro; split
  { unfold [permits_def]; intro; have y "R (b + i) /\ ~A (b + i)" { apply h2; apply h1; unfold [byte_in_def]; split >> arith }; cases y; assumption }
  { unfold [clear_def]; intro; intro; have y "R x /\ ~A x" { apply h2; apply h1; unfold [byte_in_def]; split >> assumption }; cases y; absurd }
qed

theorem slice_apart: !b k c l x. separate b k c l ==> byte_in b k x ==> ~byte_in c l x
proof intro; intro; unfold_at h1 [separate_def]; unfold_at h2 [byte_in_def]; have z "byte_in c l x" { assumption }; unfold_at z [byte_in_def]; cases h1 >> arith qed

theorem slice_in: !(R:num -> bool) b k x. permits R b k ==> byte_in b k x ==> R x
proof intro; unfold_at h1 [permits_def]; unfold_at h2 [byte_in_def]; have e "x = b + DIFF x b" { apply arith_diff_ge; assumption }; have y "R (b + DIFF x b)" { apply h1; arith }; have e2 "b + DIFF x b = x" { arith }; unfold_at y [e2]; assumption qed

theorem slice_clear: !(H:num -> bool) b k x. clear H b k ==> byte_in b k x ==> ~H x
proof intro; unfold_at h1 [clear_def]; unfold_at h2 [byte_in_def]; have n "~H x" { apply h1 >> assumption }; absurd qed

theorem crew_back: !t k (r:num -> num) v m. observed t k r v m ==> counter t = r 30
proof apply mach_induct; intro; unfold_at h1 [observed_def]; rewrite [counter_def]; assumption qed

theorem block_settles: !(P:(num -> num) -> bool) Os Good n H G r h t. block_done Os Good n H G r h t ==> (!s. s 0 = 0 ==> (!j. 15 <= j ==> ~scratch j ==> s j = r j) ==> P s) ==>
  ?g m. settles t P (veil H g m) (r 30) /\ still H (r 31) g G /\ live (\x. byte_in (r 0) (r 1 * 8) x \/ Os x) h m /\ (!i. i < n ==> Good i m)
proof
  intro; unfold_at h1 [block_done_def]; cases h1; have good "P s" { apply h2 >> assumption }
  exists "g"; exists "m"; conjs { have e "t = Mach s z y (r 30) (veil H g m) nf vf" { assumption }; rewrite [e]; rewrite [settles_def]; conjs >> { assumption | simp } } { assumption } { assumption } { assumption }
qed

theorem filed_back: !(r:num -> num). filed r ==> r 30 < WORD
proof intro; unfold_at h1 [filed_def]; assumption qed

theorem slice_byte: !(h:num -> num) b k x. ordinary b k h ==> byte_in b k x ==> h x < 256
proof intro; unfold_at h1 [ordinary_def]; unfold_at h2 [byte_in_def]; have e "x = b + DIFF x b" { apply arith_diff_ge; assumption }; have y "h (b + DIFF x b) < 256" { have g "!i. i < k ==> h (b + i) < 256" { assumption }; apply g; arith }; have e2 "b + DIFF x b = x" { arith }; unfold_at y [e2]; assumption qed

theorem live_more: !(A:num -> bool) (B:num -> bool) h n. live A h n ==> (!x. A x ==> B x) ==> live B h n
proof
  intro; unfold_at h1 [live_def, framed_def]; unfold [live_def, framed_def]; conjs >> { assumption |
    { intro; have no "~A x" { intro; have b "B x" { apply h2; assumption }; absurd }; have y "!x. ~A x ==> n x = h x" { assumption }; apply y; assumption } }
qed

theorem clear_within: !(A:num -> bool) (Ou:num -> bool) b k. (!x. byte_in b k x ==> Ou x) ==> (!x. Ou x ==> ~A x) ==> clear A b k
proof intro; unfold [clear_def]; intro; intro; have y "~A x" { apply h2; apply h1; unfold [byte_in_def]; split >> assumption }; absurd qed

theorem live_bytes: !(A:num -> bool) h m x. live A h m ==> h x < 256 ==> m x < 256
proof intro; unfold_at h1 [live_def]; have y "!x. m x = h x \/ m x < 256" { assumption }; have two "m x = h x \/ m x < 256" { apply y }; cases two { have e "m x = h x" { assumption }; rewrite [e]; assumption } { assumption } qed

theorem opened_from: !(P:num -> bool) a n lo hi. permits P a n ==> opened P a n lo hi
proof intro; unfold [opened_def]; intro; apply slice_in "P" "a" "n" >> assumption qed
