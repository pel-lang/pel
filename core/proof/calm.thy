theorem go_more: !i R W X Y r z c p h nf vf. (!x. R x ==> X x) ==> (!x. W x ==> Y x) ==>
  go i R W r z c p h nf vf = Mach r z c p h nf vf \/ go i X Y r z c p h nf vf = go i R W r z c p h nf vf
proof
  intro; by_cases "go i R W r z c p h nf vf = Mach r z c p h nf vf" { left; assumption }
  right; have ca "covers X R" { unfold [covers_def]; assumption }; have cb "covers Y W" { unfold [covers_def]; assumption }
  have da "covers R R" { unfold [covers_def]; intro; assumption }; have db "covers W W" { unfold [covers_def]; intro; assumption }
  have e1 "go i X Y r z c p h nf vf = go i anywhere anywhere r z c p h nf vf" { apply go_grant "i" "R" "W" "h" >> assumption }
  have e2 "go i R W r z c p h nf vf = go i anywhere anywhere r z c p h nf vf" { apply go_grant "i" "R" "W" "h" >> assumption }
  rewrite [e1, e2]
qed
define same_under lo top s t = same_on (\x. ~under_sp lo top x) s t;

define hushed (f:num -> instr) p = if keeps_sp (f p) then f p else Undefined;

define rooms Z lo low top (X:num -> bool) (Y:num -> bool) = (lo <= low /\ (!x. Z x <=> low <= x /\ x < (top:num)) /\ (!x. Z x ==> X x /\ Y x));

define grants (R:num -> bool) (W:num -> bool) (X:num -> bool) (Y:num -> bool) lo here =
  ((!x. R x ==> X x) /\ (!x. W x ==> Y x) /\ (!x. R x \/ W x ==> ~under_sp lo here x));

define codes (f:num -> instr) a b (Y:num -> bool) lo top (h0:num -> num) =
  ((!q. f q = Undefined \/ a <= q /\ q < b) /\
   (!q m. (!x. ~(Y x \/ under_sp lo top x) ==> m x = h0 x) ==> f q = Undefined \/ fetch m q = f q));

define leaves_rest (Y:num -> bool) lo top (h0:num -> num) s = (!x. ~(Y x \/ under_sp lo top x) ==> memory s x = h0 x);

define gets_to lo low top a b (Y:num -> bool) h0 (k:num -> mach) n t =
  (same_under lo (stack_top t) t (k n) /\ leaves_rest Y lo top h0 (k n) /\
   (!m. m < n ==> a <= place_of (k m) /\ place_of (k m) < b) /\ (!m. m <= n ==> low <= stack_top (k m) /\ stack_top (k m) <= top));

define comes_to (P:mach -> bool) lo low top a b Y h0 k = ?n t. P t /\ gets_to lo low top a b Y h0 k n t;

define calm_run Z (f:num -> instr) R W s (P:mach -> bool) lo low top X Y h0 a b g k =
  (rooms Z lo low top X Y ==> low <= stack_top s ==> stack_top s <= top ==> grants R W X Y lo (stack_top s) ==>
   codes f a b Y lo top h0 ==> leaves_rest Y lo top h0 (k 0) ==> (!n q. g n q < 256) ==>
   same_under lo (stack_top s) s (k 0) ==> disturbed X Y lo g k ==>
   comes_to P lo low top a b Y h0 k);

define calms Z f R W s P = !lo low top X Y h0 a b g k. calm_run Z f R W s P lo low top X Y h0 a b g k;

theorem same_top: !U s t. same_on U s t ==> stack_top s = stack_top t
proof intro; unfold_at h1 [same_on_def]; have a "s = Mach r z c p h nf vf" { assumption }; have b "t = Mach r z c p g nf vf" { assumption }; rewrite [a, b, stack_top_def] qed

theorem same_on_open: !U r z c p h nf vf t. same_on U (Mach r z c p h nf vf) t ==> ?g. t = Mach r z c p g nf vf /\ !q. U q ==> g q = h q
proof
  intro; unfold_at h1 [same_on_def, mach_Mach_inj]
  have x0 "r = r'" { assumption }; have x1 "z = z'" { assumption }; have x2 "c = c'" { assumption }; have x3 "p = p'" { assumption }
  have x4 "h = h'" { assumption }; have x5 "nf = nf'" { assumption }; have x6 "vf = vf'" { assumption }
  exists "g"; rewrite [x0, x1, x2, x3, x4, x5, x6]; split >> assumption
qed

theorem same_on_trans: !U s t u. same_on U s t ==> same_on U t u ==> same_on U s u
proof
  intro; unfold_at h1 [same_on_def]
  have a "s = Mach r z c p h nf vf" { assumption }; have b "t = Mach r z c p g nf vf" { assumption }
  have gh "!q. U q ==> g q = h q" { assumption }
  note o h2; unfold_at o [b]
  have w "?m. u = Mach r z c p m nf vf /\ !q. U q ==> m q = g q" { apply same_on_open; assumption }
  cases w; have d "u = Mach r z c p m nf vf" { assumption }; have mg "!q. U q ==> m q = g q" { assumption }
  rewrite [a, d]; apply twin_mach; intro
  have e1 "m q = g q" { apply mg; assumption }; have e2 "g q = h q" { apply gh; assumption }; rewrite [e1, e2]
qed

theorem same_on_less: !U V s t. same_on U s t ==> (!q. V q ==> U q) ==> same_on V s t
proof
  intro; unfold_at h1 [same_on_def]
  have a "s = Mach r z c p h nf vf" { assumption }; have b "t = Mach r z c p g nf vf" { assumption }
  have gh "!q. U q ==> g q = h q" { assumption }
  rewrite [a, b]; apply twin_mach; intro; apply gh; apply h2; assumption
qed

theorem same_on_turn: !U s t. same_on U s t ==> same_on U t s
proof
  intro; unfold_at h1 [same_on_def]
  have a "s = Mach r z c p h nf vf" { assumption }; have b "t = Mach r z c p g nf vf" { assumption }
  have gh "!q. U q ==> g q = h q" { assumption }
  rewrite [a, b]; apply twin_mach; intro; have e "g q = h q" { apply gh; assumption }; rewrite [e]
qed

theorem calms_leave: !Z f R W s P. P s ==> calms Z f R W s P
proof
  intro; unfold [calms_def, calm_run_def, comes_to_def, gets_to_def]; intro; exists "0"; exists "s"
  have e "stack_top s = stack_top (k 0)" { unfold_at h9 [same_under_def]; apply same_top "\x. ~under_sp lo (stack_top s) x"; assumption }
  split { assumption } { split { assumption } { split { assumption } { split { intro; arith } { intro; have z "m = 0" { arith }; rewrite [z]; have a "low <= stack_top (k 0)" { arith }; have b "stack_top (k 0) <= top" { arith }; split >> assumption } } } }
qed

theorem gets_top: !lo low top a b Y h0 k n t. gets_to lo low top a b Y h0 k n t ==> low <= stack_top t /\ stack_top t <= top
proof
  intro; unfold_at h1 [gets_to_def]
  have s "same_under lo (stack_top t) t (k n)" { assumption }; unfold_at s [same_under_def]
  have e "stack_top t = stack_top (k n)" { apply same_top "\x. ~under_sp lo (stack_top t) x"; assumption }
  have r "!m. m <= n ==> low <= stack_top (k m) /\ stack_top (k m) <= top" { assumption }
  rewrite [e]; apply r; arith
qed

theorem arrives_later: !P lo low top a b Y h0 k n t. gets_to lo low top a b Y h0 k n t ==> comes_to P lo low top a b Y h0 (\i. k (n + i)) ==> comes_to P lo low top a b Y h0 k
proof
  intro; unfold_at h1 [gets_to_def]; unfold_at h2 [comes_to_def, gets_to_def]
  have c1 "!m. m < n ==> a <= place_of (k m) /\ place_of (k m) < b" { assumption }
  have c2 "!m. m <= n ==> low <= stack_top (k m) /\ stack_top (k m) <= top" { assumption }
  have d1 "!m. m < n' ==> a <= place_of (k (n + m)) /\ place_of (k (n + m)) < b" { assumption }
  have d2 "!m. m <= n' ==> low <= stack_top (k (n + m)) /\ stack_top (k (n + m)) <= top" { assumption }
  unfold [comes_to_def, gets_to_def]; exists "n + n'"; exists "t'"
  split { assumption }; split { assumption }; split { assumption }
  split
  { intro; by_cases "m < n" { apply c1; assumption } { have e "n + DIFF m n = m" { have d "m = n + DIFF m n" { apply diff_spec; arith }; arith }; have w "a <= place_of (k (n + DIFF m n)) /\ place_of (k (n + DIFF m n)) < b" { apply d1; arith }; unfold_at w [e]; split >> assumption } }
  { intro; by_cases "m <= n" { apply c2; assumption } { have e "n + DIFF m n = m" { have d "m = n + DIFF m n" { apply diff_spec; arith }; arith }; have w "low <= stack_top (k (n + DIFF m n)) /\ stack_top (k (n + DIFF m n)) <= top" { apply d2; arith }; unfold_at w [e]; split >> assumption } }
qed

theorem disturbed_from: !n X Y lo g k. disturbed X Y lo g k ==> disturbed X Y lo (\i. g (n + i)) (\i. k (n + i))
proof
  intro; unfold_at h1 [disturbed_def]; unfold [disturbed_def]; intro
  have e "n + SUC n' = SUC (n + n')" { arith }; rewrite [e]; apply h1
qed

theorem calms_go: !Z f R W t P lo low top X Y h0 a b g k n. calms Z f R W t P ==> gets_to lo low top a b Y h0 k n t ==>
  rooms Z lo low top X Y ==> grants R W X Y lo (stack_top t) ==> codes f a b Y lo top h0 ==> (!n q. g n q < 256) ==> disturbed X Y lo g k ==>
  comes_to P lo low top a b Y h0 k
proof
  intro; apply arrives_later "P" "lo" "low" "top" "a" "b" "Y" "h0" "k" "n" "t" { assumption }
  have tops "low <= stack_top t /\ stack_top t <= top" { apply gets_top "lo" "low" "top" "a" "b" "Y" "h0" "k" "n"; assumption }
  have e "n + 0 = n" { arith }
  unfold_at h1 [calms_def, calm_run_def]; note parts h2; unfold_at parts [gets_to_def]
  apply h1 "lo" "low" "top" "X" "Y" "h0" "a" "b" "\i. g (n + i)" "\i. k (n + i)"
  { assumption } { cases tops; assumption } { cases tops; assumption } { assumption } { assumption } { rewrite [e]; assumption } { intro; apply h6 } { rewrite [e]; assumption } { apply disturbed_from; assumption }
qed

theorem grants_lower: !here R W X Y lo less. grants R W X Y lo here ==> less <= here ==> grants R W X Y lo less
proof
  intro; unfold_at h1 [grants_def]; unfold [grants_def]
  have dry "!x. R x \/ W x ==> ~under_sp lo here x" { assumption }
  split { assumption }; split { assumption }
  intro1; intro1; intro1; have u "under_sp lo less x" { assumption }; unfold_at u [under_sp_def]
  have n "~under_sp lo here x" { apply dry; assumption }; apply n; unfold [under_sp_def]; split { assumption } { arith }
qed
define walks lo low top a b (Y:num -> bool) h0 (here:num) (k:num -> mach) n t =
  (stack_top t = here /\ same_under lo here t (k n) /\ leaves_rest Y lo top h0 (k n) /\
   (!m. m < n ==> a <= place_of (k m) /\ place_of (k m) < b) /\ (!m. m <= n ==> low <= stack_top (k m) /\ stack_top (k m) <= top));

theorem walks_on: !lo low top a b Y h0 here k n t. a <= place_of (k 0) ==> place_of (k 0) < b ==> low <= stack_top (k 0) ==> stack_top (k 0) <= top ==>
  walks lo low top a b Y h0 here (\i. k (SUC i)) n t ==> walks lo low top a b Y h0 here k (SUC n) t
proof
  intro; unfold_at h5 [walks_def]; unfold [walks_def]; conjs { assumption } { assumption } { assumption }
  { intro; have two "m = 0 \/ ?j. m = SUC j" { apply num_cases }; cases two { have z "m = 0" { assumption }; rewrite [z]; split >> assumption } { have z "m = SUC j" { assumption }; rewrite [z]; apply h8; arith } }
  { intro; have two "m = 0 \/ ?j. m = SUC j" { apply num_cases }; cases two { have z "m = 0" { assumption }; rewrite [z]; split >> assumption } { have z "m = SUC j" { assumption }; rewrite [z]; apply h9; arith } }
qed

theorem walked: !f' R W s t. reaches f' R W s t ==> !f lo low top X Y h0 a b g k. f' = hushed f ==> low <= stack_top s ==> stack_top s <= top ==>
  grants R W X Y lo (stack_top s) ==> codes f a b Y lo top h0 ==> leaves_rest Y lo top h0 (k 0) ==>
  same_under lo (stack_top s) s (k 0) ==> disturbed X Y lo g k ==>
  ?n. walks lo low top a b Y h0 (stack_top s) k n t
proof
  apply reaches_induct
  { intro; exists "0"; unfold [walks_def]
    have e "stack_top s = stack_top (k 0)" { unfold_at h7 [same_under_def]; apply same_top "\x. ~under_sp lo (stack_top s) x"; assumption }
    conjs { simp } { assumption } { assumption } { intro; arith }
    { intro; have z "m = 0" { arith }; rewrite [z]; split >> arith } }
  { intro
    have every "!n. k (SUC n) = dstep (stirred (k n) lo (g n)) X Y" { unfold_at h9 [disturbed_def]; assumption }
    note pair h8; unfold_at pair [same_under_def, same_on_def]
    have start "s = Mach r z c p h nf vf" { assumption }
    have other "k 0 = Mach r z c p g' nf vf" { assumption }
    have agree "!q. ~under_sp lo (stack_top s) q ==> g' q = h q" { assumption }
    have sp "stack_top s = r 31" { rewrite [start, stack_top_def] }
    have dry "!q. R q ==> ~under_sp lo (r 31) q" { intro1; intro1; unfold_at h5 [grants_def]; have all "!x. R x \/ W x ==> ~under_sp lo (stack_top s) x" { assumption }; have n "~under_sp lo (stack_top s) q" { apply all; left; assumption }; unfold_at n [sp]; assumption }
    have more_r "!x. R x ==> X x" { unfold_at h5 [grants_def]; assumption }
    have more_w "!x. W x ==> Y x" { unfold_at h5 [grants_def]; assumption }
    have near "!q. ~under_sp lo (r 31) q ==> g' q = h q" { intro; apply agree; rewrite [sp]; assumption }
    have below_top "r 31 <= top" { arith }
    by_cases "keeps_sp (f' p)"
    { have quiet "keeps_sp (f' p)" { assumption }
      have code "f p = f' p" { rewrite [h2, hushed_def, quiet, cond_true] }
      have mine "step s f R W = go (f' p) R W r z c p h nf vf" { rewrite [start, step_def, code] }
      have still_sp "stack_top (step s f R W) = stack_top s" { have a "stack_top (go (f' p) R W r z c p h nf vf) = r 31" { apply go_rests; assumption }; rewrite [mine, a, sp] }
      have wrap "(?n. walks lo low top a b Y h0 (stack_top (step s f R W)) k n t) ==> ?n. walks lo low top a b Y h0 (stack_top s) k n t" { rewrite [still_sp]; intro; exists "n"; assumption }
      by_cases "f' p = Undefined"
      { have none "f' p = Undefined" { assumption }
        have e "step s f R W = s" { rewrite [start, step_def, code, none, go_def] }
        apply wrap; apply h1 "f'" "lo" "low" "top" "X" "Y" "h0" "a" "b" "g" "k" >> { { assumption } | { rewrite [e]; assumption } } }
      { have some "~(f' p = Undefined)" { assumption }
        have inside "a <= p /\ p < b" { unfold_at h6 [codes_def]; have all "!q. f' q = Undefined \/ a <= q /\ q < b" { assumption }; have w "f' p = Undefined \/ a <= p /\ p < b" { apply all }; cases w { absurd } { split >> assumption } }
        have low_p "a <= p" { cases inside; assumption }; have high_p "p < b" { cases inside; assumption }
        have real_at "!q m. (!x. ~(Y x \/ under_sp lo top x) ==> m x = h0 x) ==> f' q = Undefined \/ fetch m q = f' q" { unfold_at h6 [codes_def]; assumption }
        have kept "!q. ~(Y q \/ under_sp lo top q) ==> g' q = h0 q" { note m h7; unfold_at m [leaves_rest_def, other, memory_def]; assumption }
        have mixed_ "stirred (k 0) lo (g 0) = Mach r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf" { rewrite [other, stirred_def] }
        have same "!q. ~under_sp lo (r 31) q ==> (if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q"
        { intro; have out "~under_sp lo (r 31) q" { assumption }; have clear_ "~(lo <= q /\ q < r 31)" { unfold_at out [under_sp_def]; assumption }; rewrite [clear_, cond_false] }
        have wider "!q. ~under_sp lo top q ==> ~under_sp lo (r 31) q"
        { intro; intro; have u "under_sp lo (r 31) q" { assumption }; unfold_at u [under_sp_def]; have n "~under_sp lo top q" { assumption }; apply n; unfold [under_sp_def]; split { assumption } { arith } }
        have real "fetch (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) p = f' p"
        { have w "f' p = Undefined \/ fetch (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) p = f' p"
          { apply real_at; intro
            have both "~(Y x \/ under_sp lo top x)" { assumption }
            have out "~under_sp lo top x" { intro; apply both; right; assumption }
            have se "(if lo <= x /\ x < r 31 then g 0 x else g' x) = g' x" { apply same; apply wider; assumption }; rewrite [se]; apply kept; assumption }
          cases w { absurd } { assumption } }
        have one "SUC 0 = 1" { arith }
        have first "k 1 = go (f' p) X Y r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf"
        { note m every "0"; unfold_at m [one, mixed_, dstep_def, real]; assumption }
        have twin "same_on (\x. ~under_sp lo (r 31) x) (step s f R W) (go (f' p) R W r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf)"
        { rewrite [mine]; apply go_alike { assumption } { intro; have se "(if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q" { apply same; assumption }; rewrite [se]; apply near; assumption } }
        have more_steps_ "go (f' p) R W r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf = Mach r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf \/ go (f' p) X Y r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf = go (f' p) R W r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf" { apply go_more >> assumption }
        cases more_steps_
        { have stuck_ "go (f' p) R W r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf = Mach r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf" { assumption }
          unfold_at twin [stuck_]
          have to_zero "same_under lo (stack_top (step s f R W)) (step s f R W) (k 0)"
          { rewrite [still_sp, sp]; unfold [same_under_def]
            apply same_on_trans "\x. ~under_sp lo (r 31) x" "step s f R W" "Mach r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf" { assumption }
            rewrite [other]; apply twin_mach; intro; have se "(if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q" { apply same; assumption }; rewrite [se] }
          apply wrap; apply h1 "f'" "lo" "low" "top" "X" "Y" "h0" "a" "b" "g" "k" >> { { assumption } | { rewrite [still_sp]; assumption } } }
        { have wide "go (f' p) X Y r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf = go (f' p) R W r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf" { assumption }
          have one_step "same_under lo (stack_top (step s f R W)) (step s f R W) (k (SUC 0))" { rewrite [still_sp, sp, one, first, wide]; unfold [same_under_def]; assumption }
          have rest_ "leaves_rest Y lo top h0 (k (SUC 0))"
          { rewrite [one]; unfold [leaves_rest_def]; intro
            have both "~(Y x \/ under_sp lo top x)" { assumption }
            have dryx "~Y x" { intro; apply both; left; assumption }; have out "~under_sp lo top x" { intro; apply both; right; assumption }
            have mem "memory (go (f' p) X Y r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf) x = (if lo <= x /\ x < r 31 then g 0 x else g' x)" { note a go_memory "f' p" "X" "Y" "r" "z" "c" "p" "\x. if lo <= x /\ x < r 31 then g 0 x else g' x" "x" "nf" "vf"; apply a; assumption }
            have se "(if lo <= x /\ x < r 31 then g 0 x else g' x) = g' x" { apply same; apply wider; assumption }; rewrite [first, mem, se]; apply kept; assumption }
          have later "disturbed X Y lo (\i. g (SUC i)) (\i. k (SUC i))" { unfold [disturbed_def]; intro; apply every }
          note more h1 "f'" "lo" "low" "top" "X" "Y" "h0" "a" "b" "\i. (g:num -> num -> num) (SUC i)" "\i. (k:num -> mach) (SUC i)"
          have got "?n. walks lo low top a b Y h0 (stack_top (step s f R W)) (\i. k (SUC i)) n t" { apply more >> { { assumption } | { rewrite [still_sp]; assumption } } }
          cases got; note gone h16; unfold_at gone [still_sp]
          exists "SUC n"; apply walks_on { rewrite [other, place_of_def]; assumption } { rewrite [other, place_of_def]; assumption } { rewrite [other, stack_top_def]; arith } { rewrite [other, stack_top_def]; assumption } { assumption } } } }
    { have loud "~keeps_sp (f' p)" { assumption }
      have none "f p = Undefined" { rewrite [h2, hushed_def]; simp [loud] }
      have e "step s f R W = s" { rewrite [start, step_def, none, go_def] }
      have wrap "(?n. walks lo low top a b Y h0 (stack_top (step s f R W)) k n t) ==> ?n. walks lo low top a b Y h0 (stack_top s) k n t" { rewrite [e]; intro; exists "n"; assumption }
      apply wrap; apply h1 "f'" "lo" "low" "top" "X" "Y" "h0" "a" "b" "g" "k" >> { { assumption } | { rewrite [e]; assumption } } } }
qed
theorem calms_lift: !Z f R W s P. returns (hushed f) R W s (\t. calms Z f R W t P) ==> calms Z f R W s P
proof
  intro; unfold_at h1 [returns_def]
  unfold [calms_def, calm_run_def]; intro
  have went "?n. walks lo low top a b Y h0 (stack_top s) k n t"
  { have all "!f' lo low top X Y h0 a b g k. hushed f = hushed f' ==> low <= stack_top s ==> stack_top s <= top ==> grants R W X Y lo (stack_top s) ==> codes f' a b Y lo top h0 ==> leaves_rest Y lo top h0 (k 0) ==> same_under lo (stack_top s) s (k 0) ==> disturbed X Y lo g k ==> ?n. walks lo low top a b Y h0 (stack_top s) k n t" { apply walked; assumption }
    apply all "f" "lo" "low" "top" "X" "Y" "h0" "a" "b" "g" "k" >> { { simp } | { assumption } } }
  cases went
  note w h12; unfold_at w [walks_def]
  have level "stack_top t = stack_top s" { assumption }
  apply calms_go "Z" "f" "R" "W" "t" "P" "lo" "low" "top" "X" "Y" "h0" "a" "b" "g" "k" "n"
  { assumption } { unfold [gets_to_def]; rewrite [level]; conjs >> assumption } { assumption } { rewrite [level]; assumption } { assumption } { assumption } { assumption }
qed

theorem calms_follow: !Q Z f R W s P. calms Z f R W s Q ==> (!t. Q t ==> stack_top t <= stack_top s) ==> (!t. Q t ==> calms Z f R W t P) ==> calms Z f R W s P
proof
  intro; unfold [calms_def, calm_run_def]; intro
  have first "comes_to Q lo low top a b Y h0 k"
  { unfold_at h1 [calms_def, calm_run_def]; apply h1 "lo" "low" "top" "X" "Y" "h0" "a" "b" "g" "k" >> assumption }
  unfold_at first [comes_to_def]
  have there "gets_to lo low top a b Y h0 k n t" { assumption }
  have q "Q t" { assumption }
  have under "stack_top t <= stack_top s" { apply h2; assumption }
  apply calms_go "Z" "f" "R" "W" "t" "P" "lo" "low" "top" "X" "Y" "h0" "a" "b" "g" "k" "n"
  { apply h3; assumption } { assumption } { assumption }
  { apply grants_lower "stack_top s" >> assumption } { assumption } { assumption } { assumption }
qed

theorem calms_weaken: !Q Z f R W s P. calms Z f R W s Q ==> (!t. Q t ==> P t) ==> calms Z f R W s P
proof
  intro; unfold [calms_def, calm_run_def]; intro
  have first "comes_to Q lo low top a b Y h0 k"
  { unfold_at h1 [calms_def, calm_run_def]; apply h1 "lo" "low" "top" "X" "Y" "h0" "a" "b" "g" "k" >> assumption }
  unfold_at first [comes_to_def]; unfold [comes_to_def]; exists "n"; exists "t"; split { apply h2; assumption } { assumption }
qed
define with_frame (R:num -> bool) lo hi x = (R x \/ lo <= x /\ x < (hi:num));

define no_place (x:num) = F;

theorem first_step: !f a b Y X lo top h0 k g r z c p h nf vf i. codes f a b Y lo top h0 ==> leaves_rest Y lo top h0 (k 0) ==> r 31 <= top ==>
  same_under lo (r 31) (Mach r z c p h nf vf) (k 0) ==> disturbed X Y lo g k ==> f p = i ==> ~(i = Undefined) ==>
  ?m. k 1 = go i X Y r z c p m nf vf /\ (!q. ~under_sp lo (r 31) q ==> m q = h q) /\ (!q. under_sp lo (r 31) q ==> m q = g 0 q) /\
    place_of (k 0) = p /\ stack_top (k 0) = r 31 /\ (a <= p /\ p < b) /\ (!q. ~(Y q \/ under_sp lo top q) ==> m q = h0 q)
proof
  intro
  have o "?g'. k 0 = Mach r z c p g' nf vf /\ !q. ~under_sp lo (r 31) q ==> g' q = h q" { unfold_at h4 [same_under_def]; apply same_on_open "\x. ~under_sp lo (r 31) x"; assumption }
  cases o
  have other "k 0 = Mach r z c p g' nf vf" { assumption }
  have near "!q. ~under_sp lo (r 31) q ==> g' q = h q" { assumption }
  have every "!n. k (SUC n) = dstep (stirred (k n) lo (g n)) X Y" { unfold_at h5 [disturbed_def]; assumption }
  have kept "!q. ~(Y q \/ under_sp lo top q) ==> g' q = h0 q" { note m h2; unfold_at m [leaves_rest_def, other, memory_def]; assumption }
  have mixed_ "stirred (k 0) lo (g 0) = Mach r z c p (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) nf vf" { rewrite [other, stirred_def] }
  have same "!q. ~under_sp lo (r 31) q ==> (if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q"
  { intro; have out "~under_sp lo (r 31) q" { assumption }; have clear_ "~(lo <= q /\ q < r 31)" { unfold_at out [under_sp_def]; assumption }; rewrite [clear_, cond_false] }
  have wider "!q. ~under_sp lo top q ==> ~under_sp lo (r 31) q"
  { intro; intro; have u "under_sp lo (r 31) q" { assumption }; unfold_at u [under_sp_def]; have n "~under_sp lo top q" { assumption }; apply n; unfold [under_sp_def]; split { assumption } { arith } }
  have rest_ "!q. ~(Y q \/ under_sp lo top q) ==> (if lo <= q /\ q < r 31 then g 0 q else g' q) = h0 q"
  { intro; have both "~(Y q \/ under_sp lo top q)" { assumption }; have out "~under_sp lo top q" { intro; apply both; right; assumption }
    have se "(if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q" { apply same; apply wider; assumption }; rewrite [se]; apply kept; assumption }
  unfold_at h1 [codes_def]
  have where_ "!q. f q = Undefined \/ a <= q /\ q < b" { assumption }
  have real_at "!q m. (!x. ~(Y x \/ under_sp lo top x) ==> m x = h0 x) ==> f q = Undefined \/ fetch m q = f q" { assumption }
  have some "~(f p = Undefined)" { rewrite [h6]; assumption }
  have inside "a <= p /\ p < b" { note w where_ "p"; cases w { absurd } { split >> assumption } }
  have real "fetch (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) p = i"
  { have w "f p = Undefined \/ fetch (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) p = f p" { apply real_at; assumption }
    cases w { absurd } { have e "fetch (\x. if lo <= x /\ x < r 31 then g 0 x else g' x) p = f p" { assumption }; rewrite [e]; assumption } }
  have one "SUC 0 = 1" { arith }
  exists "\x. if lo <= x /\ x < r 31 then g 0 x else g' x"
  split { note m every "0"; unfold_at m [one, mixed_, dstep_def, real]; assumption }
  split { intro; have se "(if lo <= q /\ q < r 31 then g 0 q else g' q) = g' q" { apply same; assumption }; rewrite [se]; apply near; assumption }
  split { intro; have u "under_sp lo (r 31) q" { assumption }; unfold_at u [under_sp_def]; simp [under_sp_def] }
  split { rewrite [other, place_of_def] }; split { rewrite [other, stack_top_def] }; split { assumption } { assumption }
qed

theorem calms_sink: !n b q Z f R W H (j:num -> num) (h:num -> num) (r:num -> num) z c p nf vf P.
  f p = Subsp n ==> WSUB (r 31) n = b ==> b + n = r 31 ==> WADD p 4 = q ==> (!x. b <= x ==> x < r 31 ==> Z x /\ H x) ==> tame H j ==>
  (!i. (!x. r 31 <= x ==> i x = j x) ==> tame H i ==> calms Z f (with_frame R b (r 31)) (with_frame W b (r 31)) (Mach (UPDATE r 31 b) z c q (veil H i h) nf vf) P) ==>
  0 < n ==> calms Z f R W (Mach r z c p (veil H j h) nf vf) P
proof
  intro; unfold [calms_def, calm_run_def]; intro
  unfold_at h11 [stack_top_def]; unfold_at h12 [stack_top_def]; unfold_at h16 [stack_top_def]; unfold_at h13 [stack_top_def]
  have small "r 31 <= top" { assumption }
  have close "same_under lo (r 31) (Mach r z c p (veil H j h) nf vf) (k 0)" { assumption }
  have step_ "?m. k 1 = go (Subsp n) X Y r z c p m nf vf /\ (!x. ~under_sp lo (r 31) x ==> m x = veil H j h x) /\ (!x. under_sp lo (r 31) x ==> m x = g 0 x) /\ place_of (k 0) = p /\ stack_top (k 0) = r 31 /\ (a <= p /\ p < b') /\ (!x. ~(Y x \/ under_sp lo top x) ==> m x = h0 x)"
  { apply first_step "f" "a" "b'" "Y" "X" "lo" "top" "h0" >> { { assumption } | { simp } } }
  cases step_
  have frame_in "!x. b <= x ==> x < r 31 ==> Z x /\ H x" { assumption }
  unfold_at h9 [rooms_def]
  have lo_low "lo <= low" { assumption }
  have zone "!x. Z x <=> low <= x /\ x < top" { assumption }
  have low_b "low <= b" { have at "Z b /\ H b" { apply frame_in >> arith }; cases at; have zb "Z b" { assumption }; unfold_at zb [zone]; assumption }
  have turn "Mach (UPDATE r 31 b) z c q m nf vf = k 1" { rewrite [h18, go_def, h2, h4] }
  have bytes "!x. under_sp lo (r 31) x ==> m x < 256" { intro; have e "m x = g 0 x" { apply h20; assumption }; rewrite [e]; apply h15 }
  have tame_ "!x. H x ==> j x < 256" { unfold_at h6 [tame_def]; assumption }
  have next_ "calms Z f (with_frame R b (r 31)) (with_frame W b (r 31)) (Mach (UPDATE r 31 b) z c q (veil H (\x. if b <= x /\ x < r 31 then m x else j x) h) nf vf) P"
  { apply h7
    { intro; have no "~(b <= x /\ x < r 31)" { intro; arith }; rewrite [no, cond_false] }
    { unfold [tame_def]; intro; by_cases "b <= x /\ x < r 31"
      { have yes "b <= x /\ x < r 31" { split >> assumption }; have w "m x < 256" { apply bytes; unfold [under_sp_def]; split >> arith }; simp [yes, w] }
      { have no "~(b <= x /\ x < r 31)" { assumption }; have w "j x < 256" { apply tame_; assumption }; simp [no, w] } } }
  have match_ "!x. ~under_sp lo b x ==> m x = veil H (\x. if b <= x /\ x < r 31 then m x else j x) h x"
  { intro; by_cases "b <= x /\ x < r 31"
    { have yes "b <= x /\ x < r 31" { split >> assumption }; have in_ "Z x /\ H x" { apply frame_in >> assumption }; cases in_; simp [veil_def, yes] }
    { have no "~(b <= x /\ x < r 31)" { assumption }
      have out "~under_sp lo (r 31) x" { intro; have u "under_sp lo (r 31) x" { assumption }; unfold_at u [under_sp_def]; have nn "~under_sp lo b x" { assumption }; apply nn; unfold [under_sp_def]; split { assumption } { by_cases "x < b" { assumption } { have z1 "b <= x" { arith }; have both "b <= x /\ x < r 31" { split >> assumption }; absurd } } }
      have e "m x = veil H j h x" { apply h19; assumption }
      rewrite [e, veil_def]; simp [no] } }
  have at_low "low <= r 31" { arith }
  have grown "grants (with_frame R b (r 31)) (with_frame W b (r 31)) X Y lo b"
  { unfold_at h12 [grants_def]; unfold [grants_def]
    have r1 "!x. R x ==> X x" { assumption }; have w1 "!x. W x ==> Y x" { assumption }
    have d1 "!x. R x \/ W x ==> ~under_sp lo (r 31) x" { assumption }; have full "!x. Z x ==> X x /\ Y x" { assumption }
    have in_x "!x. b <= x ==> x < r 31 ==> X x /\ Y x" { intro1; intro1; intro1; apply full; have zh "Z x /\ H x" { apply frame_in >> assumption }; cases zh; assumption }
    split { intro1; intro1; have w "R x \/ b <= x /\ x < r 31" { have raw "with_frame R b (r 31) x" { assumption }; unfold_at raw [with_frame_def]; assumption }; cases w { apply r1; assumption } { have xy "X x /\ Y x" { apply in_x >> assumption }; cases xy; assumption } }
    split { intro1; intro1; have w "W x \/ b <= x /\ x < r 31" { have raw "with_frame W b (r 31) x" { assumption }; unfold_at raw [with_frame_def]; assumption }; cases w { apply w1; assumption } { have xy "X x /\ Y x" { apply in_x >> assumption }; cases xy; assumption } }
    intro1; intro1; intro1; have u "under_sp lo b x" { assumption }; unfold_at u [under_sp_def]
    have grow "!V. with_frame V b (r 31) x ==> V x \/ b <= x" { intro_as "V"; take "wv"; have u "V x \/ b <= x /\ x < r 31" { unfold_at wv [with_frame_def]; assumption }; cases u { left; assumption } { right; assumption } }
    have either "(R x \/ W x) \/ b <= x" { have raw "with_frame R b (r 31) x \/ with_frame W b (r 31) x" { assumption }
      cases raw { have g "R x \/ b <= x" { apply grow; assumption }; cases g { left; left; assumption } { right; assumption } } { have g "W x \/ b <= x" { apply grow; assumption }; cases g { left; right; assumption } { right; assumption } } }
    cases either >> { { arith } | { have n "~under_sp lo (r 31) x" { apply d1 >> { { left; assumption } | { right; assumption } } }; apply n; unfold [under_sp_def]; split { assumption } { arith } } } }
  have m0 "k (SUC 0) = Mach (UPDATE r 31 b) z c q m nf vf" { have one "SUC 0 = 1" { arith }; rewrite [one, turn] }
  have k1 "k 1 = Mach (UPDATE r 31 b) z c q m nf vf" { rewrite [turn] }
  have at_b "UPDATE r 31 b 31 = b" { simp [UPDATE_def] }
  have here "stack_top (Mach (UPDATE r 31 b) z c q (veil H (\x. if b <= x /\ x < r 31 then m x else j x) h) nf vf) = b" { rewrite [stack_top_def, at_b] }
  have moved "gets_to lo low top a b' Y h0 k 1 (Mach (UPDATE r 31 b) z c q (veil H (\x. if b <= x /\ x < r 31 then m x else j x) h) nf vf)"
  { unfold [gets_to_def]; rewrite [here, k1]
    split { unfold [same_under_def]; apply twin_mach; intro; apply match_; assumption }
    split { unfold [leaves_rest_def]; rewrite [memory_def]; assumption }
    split { intro; have z0 "m' = 0" { arith }; rewrite [z0, h21]; split >> assumption }
    { intro; by_cases "m' = 0" { have z0 "m' = 0" { assumption }; rewrite [z0, h22]; split >> assumption } { have z1 "m' = 1" { arith }; rewrite [z1, k1, stack_top_def, at_b]; split { assumption } { arith } } } }
  apply calms_go "Z" "f" "with_frame R b (r 31)" "with_frame W b (r 31)" "Mach (UPDATE r 31 b) z c q (veil H (\x. if b <= x /\ x < r 31 then m x else j x) h) nf vf" "P" "lo" "low" "top" "X" "Y" "h0" "a" "b'" "g" "k" "1"
  { assumption } { assumption } { unfold [rooms_def]; conjs >> assumption } { rewrite [here]; assumption } { assumption } { assumption } { assumption }
qed

theorem calms_climb: !n b q Z f R W (h:num -> num) (r:num -> num) z c p nf vf P.
  f p = Addsp n ==> WADD (r 31) n = b ==> r 31 + n = b ==> WADD p 4 = q ==> (!x. r 31 <= x ==> x < b ==> Z x) ==> 0 < n ==>
  calms Z f no_place no_place (Mach (UPDATE r 31 b) z c q h nf vf) P ==>
  calms Z f R W (Mach r z c p h nf vf) P
proof
  intro; unfold [calms_def, calm_run_def]; intro
  unfold_at h9 [stack_top_def]; unfold_at h10 [stack_top_def]; unfold_at h15 [stack_top_def]; unfold_at h11 [stack_top_def]
  have small "r 31 <= top" { assumption }
  have step_ "?m. k 1 = go (Addsp n) X Y r z c p m nf vf /\ (!x. ~under_sp lo (r 31) x ==> m x = h x) /\ (!x. under_sp lo (r 31) x ==> m x = g 0 x) /\ place_of (k 0) = p /\ stack_top (k 0) = r 31 /\ (a <= p /\ p < b') /\ (!x. ~(Y x \/ under_sp lo top x) ==> m x = h0 x)"
  { apply first_step "f" "a" "b'" "Y" "X" "lo" "top" "h0" >> { { assumption } | { simp } } }
  cases step_
  have zone "!x. Z x <=> low <= x /\ x < top" { have ro "rooms Z lo low top X Y" { assumption }; unfold_at ro [rooms_def]; assumption }
  have b_top "b <= top" { have last "Z (r 31 + DIFF n 1)" { have d "n = 1 + DIFF n 1" { apply diff_spec; arith }; apply h5 >> arith }; unfold_at last [zone]; have d "n = 1 + DIFF n 1" { apply diff_spec; arith }; arith }
  have k1 "k 1 = Mach (UPDATE r 31 b) z c q m nf vf" { have go1 "k 1 = go (Addsp n) X Y r z c p m nf vf" { assumption }; rewrite [go1, go_def, h2, h4] }
  have at_b "UPDATE r 31 b 31 = b" { simp [UPDATE_def] }
  have here "stack_top (Mach (UPDATE r 31 b) z c q h nf vf) = b" { rewrite [stack_top_def, at_b] }
  have pk "place_of (k 0) = p" { assumption }; have sk "stack_top (k 0) = r 31" { assumption }
  have moved "gets_to lo low top a b' Y h0 k 1 (Mach (UPDATE r 31 b) z c q h nf vf)"
  { unfold [gets_to_def]; rewrite [here, k1]
    split { unfold [same_under_def]; apply twin_mach; intro; have n1 "~under_sp lo b q'" { assumption }; have ma "!x. ~under_sp lo (r 31) x ==> m x = h x" { assumption }; apply ma; intro; apply n1; have u "under_sp lo (r 31) q'" { assumption }; unfold_at u [under_sp_def]; unfold [under_sp_def]; split { assumption } { arith } }
    split { unfold [leaves_rest_def]; rewrite [memory_def]; assumption }
    split { intro; have z0 "m' = 0" { arith }; rewrite [z0, pk]; split >> assumption }
    { intro; by_cases "m' = 0" { have z0 "m' = 0" { assumption }; rewrite [z0, sk]; split >> assumption } { have z1 "m' = 1" { arith }; rewrite [z1, k1, stack_top_def, at_b]; split { arith } { assumption } } } }
  apply calms_go "Z" "f" "no_place" "no_place" "Mach (UPDATE r 31 b) z c q h nf vf" "P" "lo" "low" "top" "X" "Y" "h0" "a" "b'" "g" "k" "1"
  { assumption } { assumption } { assumption } { unfold [grants_def]; have never "!x. ~no_place x" { intro; intro; have w "no_place x" { assumption }; unfold_at w [no_place_def]; absurd }
    split { intro1; intro1; have n1 "~no_place x" { apply never }; absurd }
    split { intro1; intro1; have n1 "~no_place x" { apply never }; absurd }
    { intro1; intro1; have n1 "~no_place x" { apply never }; have raw "no_place x \/ no_place x" { assumption }; cases raw >> absurd } } { assumption } { assumption } { assumption }
qed
define houses (Z:num -> bool) (H:num -> bool) = !x. H x ==> Z x;

theorem houses_minus: !Z H A. houses Z H ==> houses Z (minus H A)
proof intro; unfold_at h1 [houses_def]; unfold [houses_def, minus_def]; intro; apply h1; assumption qed

theorem houses_self: !Z. houses Z Z
proof intro; unfold [houses_def]; intro; assumption qed

theorem usable_own: !H R W a n. usable H R W a n ==> usable H H H a n
proof
  intro; unfold_at h1 [usable_def]; unfold [usable_def]; intro
  have each "H x /\ R x /\ W x" { apply h1 >> assumption }
  cases each; conjs >> assumption
qed

theorem roomy_own: !H R W s n. roomy H R W s n ==> roomy H H H s n
proof
  intro; unfold_at h1 [roomy_def]; unfold [roomy_def]
  conjs >> { assumption | { apply usable_own "H" "R" "W"; assumption } }
qed

theorem permits_with: !R lo hi a n. permits R a n ==> permits (with_frame R lo hi) a n
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def, with_frame_def]; intro
  left; apply h1; assumption
qed

theorem usable_with: !H R W lo hi n. usable H H H lo n ==> lo + n = hi ==> usable H (with_frame R lo hi) (with_frame W lo hi) lo n
proof
  intro; unfold_at h1 [usable_def]; unfold [usable_def, with_frame_def]; intro
  have each "H x /\ H x /\ H x" { apply h1 >> assumption }
  cases each
  split { assumption } { split { right; split { assumption } { arith } } { right; split { assumption } { arith } } }
qed

theorem hushed_is: !(f:num -> instr) p i. f p = i ==> keeps_sp i ==> hushed f p = i
proof intro; unfold [hushed_def]; rewrite [h1]; simp [h2] qed

theorem still_back: !H s (g:num -> num) i G. still H s g i ==> (!x. s <= x ==> i x = G x) ==> still H s g G
proof
  intro; unfold_at h1 [still_def]; unfold [still_def]
  split { intro; have a "g x = i x" { have all "!x. s <= x ==> g x = i x" { assumption }; apply all; assumption }
    have b "i x = G x" { apply h2; assumption }; rewrite [a]; assumption } { assumption }
qed
define off_stack (R:num -> bool) lo hi x = (R x /\ ~(lo <= x /\ x < (hi:num)));

define stacked_well room (inputs:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) =
  !R W r h. inputs R W r h ==> room <= r 31 /\ permits R (DIFF (r 31) room) room /\ permits W (DIFF (r 31) room) room;

define calm_image regs (inputs:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) effects laws room image =
  !R W r z c p h nf vf. aligned p ==> loaded image h p ==> p + extent image < WORD ==> untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==> inputs R W r h ==>
    calms (byte_in (DIFF (r 31) room) room) (within p (p + extent image) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31))
      (Mach r z c p h nf vf) (\t. effects r h t /\ promises regs laws r h t);

theorem permits_off: !R a n s k. permits R a n ==> clear (byte_in (DIFF s k) k) a n ==> k <= s ==> permits (off_stack R (DIFF s k) s) a n
proof
  intro; unfold_at h1 [permits_def]; unfold_at h2 [clear_def]; unfold [permits_def, off_stack_def]; intro
  split { apply h1; assumption }
  intro
  have whole "s = k + DIFF s k" { apply diff_spec; assumption }
  have none "~byte_in (DIFF s k) k (a + i)" { apply h2 >> arith }
  have some "byte_in (DIFF s k) k (a + i)" { unfold [byte_in_def]; split >> arith }
  absurd
qed

theorem promised_top: !regs laws r h t. promises regs laws r h t ==> regs <= 31 ==> stack_top t = r 31
proof
  intro; unfold_at h1 [promises_def]
  have all "!t. observed t regs r v m ==> stack_top t = r 31"
  { apply mach_induct; intro; unfold_at h4 [observed_def]; rewrite [stack_top_def]
    have rest "!i. regs <= i ==> ~scratch i ==> x0 i = r i" { assumption }; apply rest { assumption } { simp [scratch_def] } }
  apply all; assumption
qed

theorem run_here: !room image P R W r z c p h nf vf lo g k.
  calms (byte_in (DIFF (r 31) room) room) (within p (p + extent image) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31)) (Mach r z c p h nf vf) P ==>
  room <= r 31 ==> permits R (DIFF (r 31) room) room ==> permits W (DIFF (r 31) room) room ==> p + extent image < WORD ==>
  untouched W p (p + extent image) ==> readable_image R p image ==> lo + room <= r 31 ==> (!q. lo <= q ==> q + room < r 31 ==> ~R q /\ ~W q) ==>
  (!n q. g n q < 256) ==> k 0 = Mach r z c p h nf vf ==> disturbed R W lo g k ==>
  comes_to P lo (DIFF (r 31) room) (r 31) p (p + extent image) W h k
proof
  intro
  have ran "calms (byte_in (DIFF (r 31) room) room) (within p (p + extent image) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31)) (Mach r z c p h nf vf) P" { assumption }
  have free_ "!q. lo <= q ==> q + room < r 31 ==> ~R q /\ ~W q" { assumption }
  have start_ "k 0 = Mach r z c p h nf vf" { assumption }
  have own_r "!i. i < room ==> R (DIFF (r 31) room + i)" { have a "permits R (DIFF (r 31) room) room" { assumption }; unfold_at a [permits_def]; assumption }
  have own_w "!i. i < room ==> W (DIFF (r 31) room + i)" { have a "permits W (DIFF (r 31) room) room" { assumption }; unfold_at a [permits_def]; assumption }
  have back "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }
  have zone "!x. byte_in (DIFF (r 31) room) room x <=> DIFF (r 31) room <= x /\ x < r 31" { intro; unfold [byte_in_def]; split { intro; split >> arith } { intro; split >> arith } }
  have in_own "!x. DIFF (r 31) room <= x ==> x < r 31 ==> R x /\ W x"
  { intro; have e "DIFF (r 31) room + DIFF x (DIFF (r 31) room) = x" { have d "x = DIFF (r 31) room + DIFF x (DIFF (r 31) room)" { apply diff_spec; assumption }; arith }
    have small "DIFF x (DIFF (r 31) room) < room" { arith }
    have a "R (DIFF (r 31) room + DIFF x (DIFF (r 31) room))" { apply own_r; assumption }; have c_ "W (DIFF (r 31) room + DIFF x (DIFF (r 31) room))" { apply own_w; assumption }
    unfold_at a [e]; unfold_at c_ [e]; split >> assumption }
  have sees "!q. p <= q ==> q < p + extent image ==> R q /\ ~W q"
  { intro; split
    { have rd "!i. i < extent image ==> R (p + i)" { have w "readable_image R p image" { assumption }; unfold_at w [readable_image_def, permits_def]; assumption }
      have e "p + DIFF q p = q" { have d "q = p + DIFF q p" { apply diff_spec; assumption }; arith }; have small "DIFF q p < extent image" { arith }
      have at "R (p + DIFF q p)" { apply rd; assumption }; unfold_at at [e]; assumption }
    { have w "untouched W p (p + extent image)" { assumption }; unfold_at w [untouched_def]; have go_ "!q. p <= q /\ q < p + extent image ==> ~W q" { assumption }; apply go_ >> assumption } }
  have off_all "!q. p <= q ==> q < p + extent image ==> ~W q /\ ~under_sp lo (r 31) q"
  { intro; have rw "R q /\ ~W q" { apply sees >> assumption }; cases rw; split { assumption }
    intro; have u "under_sp lo (r 31) q" { assumption }; unfold_at u [under_sp_def]
    by_cases "q + room < r 31" { have n "~R q /\ ~W q" { apply free_ >> assumption }; cases n; absurd } { have o "R q /\ W q" { apply in_own >> arith }; cases o; absurd } }
  have fixed "!q (m:num -> num). (!x. ~(W x \/ under_sp lo (r 31) x) ==> m x = h x) ==> within p (p + extent image) (fetch h) q = Undefined \/ fetch m q = within p (p + extent image) (fetch h) q"
  { intro; apply fetch_fixed "\x. W x \/ under_sp lo (r 31) x"
    { unfold [untouched_def]; intro; intro
      have both "~W q /\ ~under_sp lo (r 31) q" { apply off_all >> assumption }; cases both
      have hit "W q \/ under_sp lo (r 31) q" { assumption }
      cases hit >> absurd }
    { assumption } }
  have where_ "!q. within p (p + extent image) (fetch h) q = Undefined \/ p <= q /\ q < p + extent image"
  { intro; unfold [within_def]; by_cases "p <= q /\ q + 4 <= p + extent image" { right; split { assumption } { arith } } { left; have n "~(p <= q /\ q + 4 <= p + extent image)" { assumption }; rewrite [n, cond_false] } }
  unfold_at ran [calms_def, calm_run_def]
    apply h13 "lo" "DIFF (r 31) room" "r 31" "R" "W" "h" "p" "p + extent image" "g" "k"
    { unfold [rooms_def]; split { arith } { split { assumption } { intro1; intro1; have zz "byte_in (DIFF (r 31) room) room x" { assumption }; unfold_at zz [zone]; apply in_own >> assumption } } }
    { rewrite [stack_top_def]; arith } { rewrite [stack_top_def]; arith }
    { rewrite [stack_top_def]; unfold [grants_def]
      split { intro1; intro1; have o "off_stack R (DIFF (r 31) room) (r 31) x" { assumption }; unfold_at o [off_stack_def]; assumption }
      split { intro1; intro1; have o "off_stack W (DIFF (r 31) room) (r 31) x" { assumption }; unfold_at o [off_stack_def]; assumption }
      { intro1; intro1; intro1; have u "under_sp lo (r 31) x" { assumption }; unfold_at u [under_sp_def]
        have can "(R x \/ W x) /\ ~(DIFF (r 31) room <= x /\ x < r 31)" { have raw "off_stack R (DIFF (r 31) room) (r 31) x \/ off_stack W (DIFF (r 31) room) (r 31) x" { assumption }; cases raw { have o "off_stack R (DIFF (r 31) room) (r 31) x" { assumption }; unfold_at o [off_stack_def]; split { left; assumption } { assumption } } { have o "off_stack W (DIFF (r 31) room) (r 31) x" { assumption }; unfold_at o [off_stack_def]; split { right; assumption } { assumption } } }
        cases can; have no "~(DIFF (r 31) room <= x /\ x < r 31)" { assumption }
        have low_ "x + room < r 31" { by_cases "DIFF (r 31) room <= x" { have b "DIFF (r 31) room <= x /\ x < r 31" { split >> assumption }; absurd } { arith } }
        have n "~R x /\ ~W x" { apply free_ >> assumption }; cases n; have rw "R x \/ W x" { assumption }; cases rw >> absurd } }
    { unfold [codes_def]; split >> assumption }
    { unfold [leaves_rest_def]; rewrite [start_, memory_def]; intro; simp }
    { assumption }
    { rewrite [start_]; unfold [same_under_def]; apply twin_mach; intro; simp }
    { assumption }
qed

theorem calm_covered: !regs inputs effects laws room image. calm_image regs inputs effects laws room image ==> stacked_well room inputs ==> regs <= 31 ==>
  covered regs inputs effects laws room image
proof
  intro; unfold [covered_def]; intro
  have sw "room <= r 31 /\ permits R (DIFF (r 31) room) room /\ permits W (DIFF (r 31) room) room" { unfold_at h2 [stacked_well_def]; apply h2 "R" "W" "r" "h"; assumption }
  cases sw
  have fits "room <= r 31" { assumption }
  have back "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }
  have ran "calms (byte_in (DIFF (r 31) room) room) (within p (p + extent image) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31)) (Mach r z c p h nf vf) (\t. effects r h t /\ promises regs laws r h t)"
  { unfold_at h1 [calm_image_def]; apply h1 >> assumption }
  have got "comes_to (\t. effects r h t /\ promises regs laws r h t) lo (DIFF (r 31) room) (r 31) p (p + extent image) W h k" { apply run_here "room" "image" "\t. effects r h t /\ promises regs laws r h t" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo" "g" "k" >> assumption }
  unfold_at got [comes_to_def, gets_to_def]
  have prom "promises regs laws r h t" { assumption }
  have flat "stack_top t = r 31" { apply promised_top "regs" "laws" "r" "h" >> assumption }
  have near "same_under lo (stack_top t) t (k n)" { assumption }; unfold_at near [flat, same_under_def]
  have levels "!m. m <= n ==> DIFF (r 31) room <= stack_top (k m) /\ stack_top (k m) <= r 31" { assumption }
  exists "n"; exists "t"
  split { assumption }
  split { intro; have l "DIFF (r 31) room <= stack_top (k m) /\ stack_top (k m) <= r 31" { apply levels; assumption }; cases l; split { assumption } { arith } }
  split { apply same_alike; assumption }
  split >> assumption
qed

theorem promised_place: !k laws r h t. promises k laws r h t ==> place_of t = r 30
proof
  intro; unfold_at h1 [promises_def]
  have all "!t. observed t k r v m ==> place_of t = r 30"
  { apply mach_induct; intro; unfold_at h3 [observed_def]; rewrite [place_of_def]; assumption }
  apply all; assumption
qed

theorem agrees_place: !lo top s t. agrees lo top s t ==> place_of s = place_of t
proof intro; unfold_at h1 [agrees_def]; rewrite [h1, h2, place_of_def] qed

define halts (R:num -> bool) (W:num -> bool) lo (g:num -> num -> num) (k:num -> mach) m = (dstep (stirred (k m) lo (g m)) R W = stirred (k m) lo (g m));

theorem stir_twice: !s lo g. stirred (stirred s lo g) lo g = stirred s lo g
proof
  apply mach_induct; intro; rewrite [stirred_def]
  have e "(\x. if lo <= x /\ x < x0 31 then g x else if lo <= x /\ x < x0 31 then g x else x4 x) = (\x. if lo <= x /\ x < x0 31 then g x else x4 x)" { ext; by_cases "lo <= x /\ x < x0 31" { simp } { simp } }
  rewrite [e]
qed

theorem stir_place: !s lo g. place_of (stirred s lo g) = place_of s
proof apply mach_induct; intro; rewrite [stirred_def, place_of_def] qed

theorem dstep_more: !s R W X Y. (!x. R x ==> X x) ==> (!x. W x ==> Y x) ==> dstep s R W = s \/ dstep s X Y = dstep s R W
proof
  apply mach_induct; intro; rewrite [dstep_def]; apply go_more >> assumption
qed

theorem first_one: !(P:num -> bool) m. P m ==> ?n. P n /\ !i. i < n ==> ~P i
proof
  intro1; apply wf_induct; intro_as "m"; take "less"; intro
  by_cases "?j. j < m /\ P j"
  { apply less "j" >> assumption }
  { exists "m"; split { assumption }; intro; intro; have none "~(?j. j < m /\ P j)" { assumption }; apply none; exists "i"; split >> assumption }
qed

theorem run_lesser: !X Y R W lo g k. disturbed X Y lo g k ==> (!x. R x ==> X x) ==> (!x. W x ==> Y x) ==> (!m. ~halts R W lo g k m) ==> disturbed R W lo g k
proof
  intro; unfold_at h1 [disturbed_def]; unfold [disturbed_def]; intro
  have on "dstep (stirred (k n) lo (g n)) R W = stirred (k n) lo (g n) \/ dstep (stirred (k n) lo (g n)) X Y = dstep (stirred (k n) lo (g n)) R W" { apply dstep_more >> assumption }
  have not "~halts R W lo g k n" { apply h4 }; unfold_at not [halts_def]
  have step_ "k (SUC n) = dstep (stirred (k n) lo (g n)) X Y" { apply h1 }
  cases on { absurd } { have e "dstep (stirred (k n) lo (g n)) X Y = dstep (stirred (k n) lo (g n)) R W" { assumption }; rewrite [step_]; assumption }
qed

define halted (m:num) (g:num -> num -> num) i = if i <= m then g i else g m;
define halting (m:num) lo (g:num -> num -> num) (k:num -> mach) i = if i <= m then k i else stirred (k m) lo (g m);

theorem run_halted: !X Y R W lo g k m. disturbed X Y lo g k ==> (!x. R x ==> X x) ==> (!x. W x ==> Y x) ==> halts R W lo g k m ==> (!i. i < m ==> ~halts R W lo g k i) ==>
  disturbed R W lo (halted m g) (halting m lo g k)
proof
  intro; unfold_at h1 [disturbed_def]; unfold [disturbed_def]; intro; unfold_at h4 [halts_def]
  by_cases "SUC n <= m"
  { have a "n <= m" { arith }; have b "n < m" { arith }
    have on "dstep (stirred (k n) lo (g n)) R W = stirred (k n) lo (g n) \/ dstep (stirred (k n) lo (g n)) X Y = dstep (stirred (k n) lo (g n)) R W" { apply dstep_more >> assumption }
    have not "~halts R W lo g k n" { apply h5; assumption }; unfold_at not [halts_def]
    have step_ "k (SUC n) = dstep (stirred (k n) lo (g n)) X Y" { apply h1 }
    simp [halting_def, halted_def, h6, a]
    cases on { absurd } { have e "dstep (stirred (k n) lo (g n)) X Y = dstep (stirred (k n) lo (g n)) R W" { assumption }; { assumption | { rewrite [step_]; assumption } } } }
  { by_cases "n <= m"
    { have e "n = m" { arith }; have f_ "~SUC m <= m" { arith }; have g_ "m <= m" { arith }; simp [halting_def, halted_def, e, f_, g_]; { assumption | { rewrite [h4] } } }
    { simp [halting_def, halted_def, h6, h7]; { assumption | { rewrite [stir_twice, h4] } } } }
qed

theorem covered_deeper: !k' accepted effect laws used image n' requested shown claim room.
  covered k' accepted effect laws used image ==> used <= room ==>
  (!R W r h. requested R W r h ==> room <= r 31 /\ permits W (DIFF (r 31) room) room /\ accepted (off_stack R (DIFF (r 31) room) (DIFF (r 31) used)) (off_stack W (DIFF (r 31) room) (DIFF (r 31) used)) r h) ==>
  (!R W r h t. requested R W r h ==> effect r h t ==> promises k' laws r h t ==> shown r h t /\ promises n' claim r h t) ==>
  covered n' requested shown claim room image
proof
  intro; unfold [covered_def]; intro
  have from "room <= r 31 /\ permits W (DIFF (r 31) room) room /\ accepted (off_stack R (DIFF (r 31) room) (DIFF (r 31) used)) (off_stack W (DIFF (r 31) room) (DIFF (r 31) used)) r h" { apply h3; assumption }
  cases from
  have high "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }
  have near "r 31 = used + DIFF (r 31) used" { apply diff_spec; arith }
  obtain "?A:num -> bool. A = off_stack R (DIFF (r 31) room) (DIFF (r 31) used)" { exists "off_stack R (DIFF (r 31) room) (DIFF (r 31) used)"; rewrite [reflexive] }
  obtain "?B:num -> bool. B = off_stack W (DIFF (r 31) room) (DIFF (r 31) used)" { exists "off_stack W (DIFF (r 31) room) (DIFF (r 31) used)"; rewrite [reflexive] }
  have ea "A = off_stack R (DIFF (r 31) room) (DIFF (r 31) used)" { assumption }
  have eb "B = off_stack W (DIFF (r 31) room) (DIFF (r 31) used)" { assumption }
  have ok "accepted A B r h" { rewrite [ea, eb]; assumption }
  have sub_a "!x. A x ==> R x /\ ~(DIFF (r 31) room <= x /\ x < DIFF (r 31) used)" { intro; have in "A x" { assumption }; unfold_at in [ea, off_stack_def]; split >> assumption }
  have sub_b "!x. B x ==> W x /\ ~(DIFF (r 31) room <= x /\ x < DIFF (r 31) used)" { intro; have in "B x" { assumption }; unfold_at in [eb, off_stack_def]; split >> assumption }
  have less_a "!x. A x ==> R x" { intro; have two "R x /\ ~(DIFF (r 31) room <= x /\ x < DIFF (r 31) used)" { apply sub_a; assumption }; cases two; assumption }
  have less_b "!x. B x ==> W x" { intro; have two "W x /\ ~(DIFF (r 31) room <= x /\ x < DIFF (r 31) used)" { apply sub_b; assumption }; cases two; assumption }
  have free "untouched B p (p + extent image)" { have w "untouched W p (p + extent image)" { assumption }; unfold_at w [untouched_def]; unfold [untouched_def]; intro; intro; have dry "~W q" { have all "!q. p <= q /\ q < p + extent image ==> ~W q" { assumption }; apply all >> assumption }; have wet "W q" { apply less_b; assumption }; absurd }
  have dry "!q. p <= q ==> q < p + extent image ==> ~W q" { intro; have w "untouched W p (p + extent image)" { assumption }; unfold_at w [untouched_def]; have all "!q. p <= q /\ q < p + extent image ==> ~W q" { assumption }; have no "~W q" { apply all >> assumption }; absurd }
  have wet "!q. DIFF (r 31) room <= q ==> q < DIFF (r 31) used ==> W q"
  { intro; have w "permits W (DIFF (r 31) room) room" { assumption }; unfold_at w [permits_def]
    have e "DIFF (r 31) room + DIFF q (DIFF (r 31) room) = q" { have d "q = DIFF (r 31) room + DIFF q (DIFF (r 31) room)" { apply diff_spec; assumption }; arith }
    have at "W (DIFF (r 31) room + DIFF q (DIFF (r 31) room))" { have all "!i. i < room ==> W (DIFF (r 31) room + i)" { assumption }; apply all; arith }
    unfold_at at [e]; assumption }
  have seen "readable_image A p image"
  { have w "readable_image R p image" { assumption }; unfold_at w [readable_image_def, permits_def]; unfold [readable_image_def, permits_def]; intro
    have mine "R (p + i)" { have all "!i. i < extent image ==> R (p + i)" { assumption }; apply all; assumption }
    rewrite [ea, off_stack_def]; split { assumption }; intro
    have on "W (p + i)" { apply wet >> assumption }; have off "~W (p + i)" { apply dry >> arith }; absurd }
  have beyond "!q. lo <= q ==> q + used < r 31 ==> ~A q /\ ~B q"
  { intro; by_cases "q + room < r 31"
    { have no "~R q /\ ~W q" { apply h13 >> assumption }; cases no; split { intro; have a "R q" { apply less_a; assumption }; absurd } { intro; have a "W q" { apply less_b; assumption }; absurd } }
    { have hole "DIFF (r 31) room <= q /\ q < DIFF (r 31) used" { split >> arith }
      split { intro; have two "R q /\ ~(DIFF (r 31) room <= q /\ q < DIFF (r 31) used)" { apply sub_a; assumption }; cases two; absurd } { intro; have two "W q /\ ~(DIFF (r 31) room <= q /\ q < DIFF (r 31) used)" { apply sub_b; assumption }; cases two; absurd } } }
  have fits "lo + used <= r 31" { arith }
  have claim "!G K. K 0 = Mach r z c p h nf vf ==> disturbed A B lo G K ==> (!n q. G n q < 256) ==> ?n t. (!m. m < n ==> p <= place_of (K m) /\ place_of (K m) < p + extent image) /\ (!m. m <= n ==> stack_top (K m) <= r 31 /\ r 31 <= stack_top (K m) + used) /\ agrees lo (r 31) t (K n) /\ effect r h t /\ promises k' laws r h t"
  { intro; unfold_at h1 [covered_def]; apply h1 "A" "B" "r" "z" "c" "p" "h" "nf" "vf" "lo" "G" "K" >> assumption }
  have finish "!n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) ==> (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + used) ==> agrees lo (r 31) t (k n) ==> effect r h t ==> promises k' laws r h t ==> ?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\ (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\ agrees lo (r 31) t (k n) /\ shown r h t /\ promises n' claim r h t"
  { intro; exists "n"; exists "t"; split { assumption }
    split { intro; have two "stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + used" { have all "!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + used" { assumption }; apply all; assumption }; cases two; split { assumption } { arith } }
    split { assumption }; apply h4 "R" "W" >> assumption }
  by_cases "?m. halts A B lo g k m"
  { have least "?n. halts A B lo g k n /\ !i. i < n ==> ~halts A B lo g k i" { apply first_one "\m. halts A B lo g k m" "m"; assumption }
    cases least
    have start "halting n lo g k 0 = Mach r z c p h nf vf" { have low "0 <= n" { arith }; simp [halting_def, low]; assumption }
    have goes "disturbed A B lo (halted n g) (halting n lo g k)" { apply run_halted "R" "W" >> assumption }
    have bytes "!x q. halted n g x q < 256" { intro; unfold [halted_def]; by_cases "x <= n" { have c_ "x <= n" { assumption }; simp [c_]; apply h14 } { have c_ "~x <= n" { assumption }; simp [c_]; apply h14 } }
    have got "?j t. (!m. m < j ==> p <= place_of (halting n lo g k m) /\ place_of (halting n lo g k m) < p + extent image) /\ (!m. m <= j ==> stack_top (halting n lo g k m) <= r 31 /\ r 31 <= stack_top (halting n lo g k m) + used) /\ agrees lo (r 31) t (halting n lo g k j) /\ effect r h t /\ promises k' laws r h t" { apply claim "halted n g" "halting n lo g k" >> assumption }
    cases got
    have still_in "!x. x <= n ==> halting n lo g k x = k x" { intro; have low "x <= n" { assumption }; simp [halting_def, low] }
    by_cases "j <= n"
    { apply finish "j" "t"
      { intro_as "x"; take "within_"; have e "halting n lo g k x = k x" { apply still_in; arith }; have two "p <= place_of (halting n lo g k x) /\ place_of (halting n lo g k x) < p + extent image" { have all "!m. m < j ==> p <= place_of (halting n lo g k m) /\ place_of (halting n lo g k m) < p + extent image" { assumption }; apply all; assumption }; unfold_at two [e]; split >> assumption }
      { intro_as "x"; take "within_"; have e "halting n lo g k x = k x" { apply still_in; arith }; have two "stack_top (halting n lo g k x) <= r 31 /\ r 31 <= stack_top (halting n lo g k x) + used" { have all "!m. m <= j ==> stack_top (halting n lo g k m) <= r 31 /\ r 31 <= stack_top (halting n lo g k m) + used" { assumption }; apply all; assumption }; unfold_at two [e]; split >> assumption }
      { have e "halting n lo g k j = k j" { apply still_in; assumption }; have a "agrees lo (r 31) t (halting n lo g k j)" { assumption }; unfold_at a [e]; assumption }
      { assumption } { assumption } }
    { have e "halting n lo g k n = k n" { apply still_in; arith }
      have two "p <= place_of (halting n lo g k n) /\ place_of (halting n lo g k n) < p + extent image" { have all "!m. m < j ==> p <= place_of (halting n lo g k m) /\ place_of (halting n lo g k m) < p + extent image" { assumption }; apply all; arith }
      unfold_at two [e]
      have last "halting n lo g k j = stirred (k n) lo (g n)" { have high_ "~j <= n" { assumption }; simp [halting_def, high_] }
      have a "agrees lo (r 31) t (halting n lo g k j)" { assumption }; unfold_at a [last]
      have same_place "place_of t = place_of (stirred (k n) lo (g n))" { apply agrees_place "lo" "r 31"; assumption }
      have there "place_of (stirred (k n) lo (g n)) = place_of (k n)" { apply stir_place }
      have back "place_of t = r 30" { apply promised_place "k'" "laws" "r" "h"; assumption }
      have here_ "r 30 = place_of (k n)" { arith }
      have wrong "F" { cases h10 >> arith }; absurd } }
  { have goes "disturbed A B lo g k" { apply run_lesser "R" "W" { assumption } { assumption } { assumption } { intro; intro; have none "~(?m. halts A B lo g k m)" { assumption }; apply none; exists "m"; assumption } }
    have got "?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\ (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + used) /\ agrees lo (r 31) t (k n) /\ effect r h t /\ promises k' laws r h t" { apply claim "g" "k" >> assumption }
    cases got; apply finish "n" "t" >> assumption }
qed

theorem permits_level: !R a n d. permits R a n ==> permits (off_stack R d d) a n
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def, off_stack_def]; intro
  split { apply h1; assumption } { intro; arith }
qed

theorem permits_aside: !room s R a n used. permits R a n ==> separate a n (DIFF s room) room ==> used <= room ==> room <= s ==>
  permits (off_stack R (DIFF s room) (DIFF s used)) a n
proof
  intro; unfold_at h1 [permits_def]; unfold_at h2 [separate_def]; unfold [permits_def, off_stack_def]; intro
  have deep_ "s = room + DIFF s room" { apply diff_spec; assumption }
  have high "s = used + DIFF s used" { apply diff_spec; arith }
  split { apply h1; assumption } { intro; cases h2 >> arith }
qed

theorem permits_beneath: !room R s used. permits R (DIFF s room) room ==> used <= room ==> room <= s ==>
  permits (off_stack R (DIFF s room) (DIFF s used)) (DIFF s used) used
proof
  intro; have own "permits R (DIFF s used) used" { apply shallow_permits "room" >> assumption }
  unfold_at own [permits_def]; unfold [permits_def, off_stack_def]; intro
  split { have all "!i. i < used ==> R (DIFF s used + i)" { assumption }; apply all; assumption } { intro; arith }
qed

theorem permits_none: !R a. permits R a 0
proof intro; unfold [permits_def]; intro; arith qed

theorem hushed_code: !code (f:num -> instr) p. installed code f p ==> all_keep_sp code ==> installed code (hushed f) p
proof
  apply code_induct
  { intro; rewrite [installed_def] }
  { intro; unfold_at h2 [installed_def]; unfold_at h3 [all_keep_sp_def]; rewrite [installed_def]; split { apply hushed_is >> assumption } { apply h1 >> assumption } }
qed

theorem agrees_same: !lo top s t. agrees lo top s t ==> same_on (\x. ~under_sp lo top x) s t
proof
  intro; unfold_at h1 [agrees_def]; unfold [same_on_def]
  exists "r"; exists "z"; exists "c"; exists "p"; exists "h"; exists "g"; exists "nf"; exists "vf"
  split { assumption }; split { assumption }
  intro; have far "!q. ~(lo <= q /\ q < top) ==> g q = h q" { assumption }; apply far; unfold_at h4 [under_sp_def]; assumption
qed

theorem stir_same: !s t lo g. same_on (\x. ~under_sp lo (stack_top s) x) s t ==> stirred s lo g = stirred t lo g
proof
  intro; unfold_at h1 [same_on_def]
  have a "s = Mach r z c p h nf vf" { assumption }; have b "t = Mach r z c p g' nf vf" { assumption }
  have near "!q. ~under_sp lo (stack_top s) q ==> g' q = h q" { assumption }; unfold_at near [a, stack_top_def, under_sp_def]
  rewrite [a, b, stirred_def]
  have e "(\x. if lo <= x /\ x < r 31 then g x else h x) = (\x. if lo <= x /\ x < r 31 then g x else g' x)" { ext; by_cases "lo <= x /\ x < r 31" { simp } { have same "g' x = h x" { apply h4; assumption }; simp [same] } }
  rewrite [e]
qed

theorem same_place: !U s t. same_on U s t ==> place_of s = place_of t
proof intro; unfold_at h1 [same_on_def]; have a "s = Mach r z c p h nf vf" { assumption }; have b "t = Mach r z c p g nf vf" { assumption }; rewrite [a, b, place_of_def] qed

define begun (s:mach) (k:num -> mach) n i = if i = 0 then s else k (n + i);

theorem begun_on: !R W lo g k n s. disturbed R W lo g k ==> same_on (\x. ~under_sp lo (stack_top s) x) s (k n) ==> disturbed R W lo (\i. g (n + i)) (begun s k n)
proof
  intro; unfold_at h1 [disturbed_def]; unfold [disturbed_def]; intro
  have next "n + SUC n' = SUC (n + n')" { arith }
  have here_ "begun s k n (SUC n') = k (SUC (n + n'))" { simp [begun_def, next] }
  have on "k (SUC (n + n')) = dstep (stirred (k (n + n')) lo (g (n + n'))) R W" { apply h1 }
  rewrite [here_, on]
  by_cases "n' = 0"
  { have z "n' = 0" { assumption }; have e "n + 0 = n" { arith }; have same "stirred s lo (g n) = stirred (k n) lo (g n)" { apply stir_same; assumption }; simp [begun_def, z, e, same] }
  { have z "~(n' = 0)" { assumption }; simp [begun_def, z] }
qed

theorem covered_fronted: !n (low:(num -> num) -> (num -> num) -> num -> num) (bound:(num -> bool) -> (num -> num) -> (num -> num) -> bool) code lead k' entry effect laws room outer after laws'' rest.
  extent lead = n ==> size code = n ==> all_keep_sp code ==> (!p. aligned p ==> aligned (p + n)) ==>
  (!h p. aligned p /\ loaded lead h p ==> installed code (fetch h) p) ==>
  (!r h. low r h 30 = r 30) ==> (!r h. low r h 31 = r 31) ==>
  (!f R W r z c p h nf vf P. installed code f p ==> p + n < WORD ==> bound R r h ==>
    returns f R W (Mach (low r h) z c (p + n) h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P) ==>
  covered k' entry effect laws room rest ==>
  (!R W r h. outer R W r h ==> room <= r 31 /\ permits R (DIFF (r 31) room) room /\ permits W (DIFF (r 31) room) room /\
    bound (off_stack R (DIFF (r 31) room) (r 31)) r h /\ entry R W (low r h) h) ==>
  (!r h t. effect (low r h) h t ==> promises k' laws (low r h) h t ==> after r h t /\ promises k' laws'' r h t) ==>
  covered k' outer after laws'' room (join lead rest)
proof
  intro; unfold [covered_def]; rewrite [grouped_size, h1]; intro
  have given "room <= r 31 /\ permits R (DIFF (r 31) room) room /\ permits W (DIFF (r 31) room) room /\ bound (off_stack R (DIFF (r 31) room) (r 31)) r h /\ entry R W (low r h) h" { apply h10; assumption }
  cases given
  have parts "loaded lead h p /\ loaded rest h (p + extent lead)" { apply grouped_load; assumption }
  unfold_at parts [h1]
  have long "extent (join lead rest) = n + extent rest" { rewrite [grouped_size, h1] }
  have lead_in "installed code (within p (p + extent (join lead rest)) (fetch h)) p" { rewrite [long]; apply installed_within { apply h5 >> assumption } { arith } { arith } }
  have start_ "calms (byte_in (DIFF (r 31) room) room) (within p (p + extent (join lead rest)) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31)) (Mach r z c p h nf vf) (\t. t = Mach (low r h) z c (p + n) h nf vf)"
  { apply calms_lift; apply h8 { apply hushed_code >> assumption } { arith } { assumption } { apply leave; apply calms_leave; rewrite [reflexive] } }
  have first "comes_to (\t. t = Mach (low r h) z c (p + n) h nf vf) lo (DIFF (r 31) room) (r 31) p (p + extent (join lead rest)) W h k"
  { apply run_here "room" "join lead rest" "\t. t = Mach (low r h) z c (p + n) h nf vf" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo" "g" "k" >> { assumption | { rewrite [long]; assumption } } }
  unfold_at first [comes_to_def, gets_to_def]
  obtain "?s. s = Mach (low r h) z c (p + n) h nf vf" { exists "Mach (low r h) z c (p + n) h nf vf"; rewrite [reflexive] }
  have es "s = Mach (low r h) z c (p + n) h nf vf" { assumption }
  have top_ "stack_top s = r 31" { rewrite [es, stack_top_def]; apply h7 }
  have at_ "place_of s = p + n" { rewrite [es, place_of_def] }
  have near "same_on (\x. ~under_sp lo (stack_top s) x) s (k n')"
  { have raw "same_under lo (stack_top t) t (k n')" { assumption }; have et "t = s" { rewrite [es]; assumption }; unfold_at raw [et, same_under_def]; assumption }
  have before "!m. m < n' ==> p <= place_of (k m) /\ place_of (k m) < p + extent (join lead rest)" { assumption }
  have levels "!m. m <= n' ==> DIFF (r 31) room <= stack_top (k m) /\ stack_top (k m) <= r 31" { assumption }
  have goes "disturbed R W lo (\i. g (n' + i)) (begun s k n')" { apply begun_on >> assumption }
  have reach "!q. p + n <= q ==> q < p + n + extent rest ==> p <= q /\ q < p + (n + extent rest)" { intro; split >> arith }
  have dry "untouched W (p + n) (p + n + extent rest)" { unfold [untouched_def]; intro; have w "untouched W p (p + (n + extent rest))" { assumption }; unfold_at w [untouched_def]; have all "!q. p <= q /\ q < p + (n + extent rest) ==> ~W q" { assumption }; have no "~W q" { apply all >> arith }; absurd }
  have seen "readable_image R (p + n) rest"
  { have w "readable_image R p (join lead rest)" { assumption }; unfold_at w [readable_image_def, permits_def, long]; unfold [readable_image_def, permits_def]; intro
    have all "!i. i < n + extent rest ==> R (p + i)" { assumption }; have same "p + n + i = p + (n + i)" { arith }; rewrite [same]; apply all; arith }
  have link "low r h 30 = r 30" { apply h6 }
  have sp "low r h 31 = r 31" { apply h7 }
  have beyond "low r h 30 < p + n \/ p + n + extent rest <= low r h 30" { rewrite [link]; cases h17 { left; arith } { right; arith } }
  have second_ "?j u. (!m. m < j ==> p + n <= place_of (begun s k n' m) /\ place_of (begun s k n' m) < p + n + extent rest) /\ (!m. m <= j ==> stack_top (begun s k n' m) <= low r h 31 /\ low r h 31 <= stack_top (begun s k n' m) + room) /\ agrees lo (low r h 31) u (begun s k n' j) /\ effect (low r h) h u /\ promises k' laws (low r h) h u"
  { unfold_at h9 [covered_def]
    apply h9 "R" "W" "low r h" "z" "c" "p + n" "h" "nf" "vf" "lo" "\i. g (n' + i)" "begun s k n'"
    { apply h4; assumption } { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { rewrite [sp]; assumption } { rewrite [sp]; assumption }
    { intro; apply h21 } { have z0 "0 = 0" { arith }; simp [begun_def]; assumption } { assumption } }
  unfold_at second_ [sp]
  have after_places "!m. m < j ==> p + n <= place_of (begun s k n' m) /\ place_of (begun s k n' m) < p + n + extent rest" { assumption }
  have after_levels "!m. m <= j ==> stack_top (begun s k n' m) <= r 31 /\ r 31 <= stack_top (begun s k n' m) + room" { assumption }
  have same_at "place_of (k n') = p + n" { have e "place_of s = place_of (k n')" { apply same_place "\x. ~under_sp lo (stack_top s) x"; assumption }; arith }
  have later "!d. 0 < d ==> begun s k n' d = k (n' + d)" { intro; have z "~(d = 0)" { arith }; simp [begun_def, z] }
  have zero "begun s k n' 0 = s" { simp [begun_def] }
  exists "n' + j"; exists "u"
  split
  { intro_as "m"; take "within_"; by_cases "m < n'"
    { have two "p <= place_of (k m) /\ place_of (k m) < p + extent (join lead rest)" { apply before; assumption }; unfold_at two [long]; split >> assumption }
    { have cut_ "m = n' + DIFF m n'" { apply diff_spec; arith }; have less "DIFF m n' < j" { arith }
      by_cases "DIFF m n' = 0"
      { have e "m = n'" { arith }; have two "p + n <= place_of (begun s k n' 0) /\ place_of (begun s k n' 0) < p + n + extent rest" { apply after_places; arith }; unfold_at two [zero, at_]; rewrite [e, same_at]; split >> arith }
      { have e "begun s k n' (DIFF m n') = k (n' + DIFF m n')" { apply later; arith }; have two "p + n <= place_of (begun s k n' (DIFF m n')) /\ place_of (begun s k n' (DIFF m n')) < p + n + extent rest" { apply after_places; assumption }; have back_ "n' + DIFF m n' = m" { arith }; unfold_at two [e, back_]; split >> arith } } }
  split
  { intro_as "m"; take "within_"; by_cases "m <= n'"
    { have two "DIFF (r 31) room <= stack_top (k m) /\ stack_top (k m) <= r 31" { apply levels; assumption }; have back_ "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }; cases two; split { assumption } { arith } }
    { have cut_ "m = n' + DIFF m n'" { apply diff_spec; arith }
      have e "begun s k n' (DIFF m n') = k (n' + DIFF m n')" { apply later; arith }; have two "stack_top (begun s k n' (DIFF m n')) <= r 31 /\ r 31 <= stack_top (begun s k n' (DIFF m n')) + room" { apply after_levels; arith }; have back_ "n' + DIFF m n' = m" { arith }; unfold_at two [e, back_]; split >> assumption } }
  split
  { by_cases "j = 0"
    { have ej "j = 0" { assumption }; have a "agrees lo (r 31) u (begun s k n' j)" { assumption }; unfold_at a [ej, zero]
      have one "same_on (\x. ~under_sp lo (r 31) x) u s" { apply agrees_same; assumption }
      unfold_at near [top_]; have two "same_on (\x. ~under_sp lo (r 31) x) s (k n')" { assumption }
      have end_ "n' + j = n'" { arith }; rewrite [end_]; apply same_alike; apply same_on_trans "\x. ~under_sp lo (r 31) x" "u" "s" >> assumption }
    { have e "begun s k n' j = k (n' + j)" { apply later; arith }; have a "agrees lo (r 31) u (begun s k n' j)" { assumption }; unfold_at a [e]; assumption } }
  apply h11 >> assumption
qed

theorem permits_above: !R lo s n. permits R s n ==> permits (off_stack R lo s) s n
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def, off_stack_def]; intro
  split { apply h1; assumption } { intro; arith }
qed

theorem covered_weaker: !k' inner given laws room image granted wanted laws''.
  covered k' inner given laws room image ==>
  (!R W r h. granted R W r h ==> inner R W r h) ==>
  (!r h t. given r h t ==> promises k' laws r h t ==> wanted r h t /\ promises k' laws'' r h t) ==>
  covered k' granted wanted laws'' room image
proof
  intro; unfold [covered_def]; intro
  have ends "?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\ (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\ agrees lo (r 31) t (k n) /\ given r h t /\ promises k' laws r h t"
  { unfold_at h1 [covered_def]; apply h1 "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo" "g" "k" >> { assumption | { apply h2; assumption } } }
  cases ends
  exists "n"; exists "t"; split { assumption }; split { assumption }; split { assumption }; apply h3 >> assumption
qed

theorem stirred_quiet: !s lo. stirred s lo (memory s) = s
proof
  apply mach_induct; intro; rewrite [stirred_def, memory_def]; simp
qed

theorem covered_quiet: !regs inputs effects laws room image.
  covered regs inputs effects laws room image ==>
  !R W (r:num -> num) z c p (h:num -> num) nf vf k.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    inputs R W r h ==> room <= r 31 ==>
    (!n q. memory (k n) q < 256) ==>
    k 0 = Mach r z c p h nf vf ==> (!n. k (SUC n) = dstep (k n) R W) ==>
    ?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\
      (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\
      agrees (DIFF (r 31) room) (r 31) t (k n) /\ effects r h t /\ promises regs laws r h t
proof
  intro; unfold_at h1 [covered_def]
  have back "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }
  have run "disturbed R W (DIFF (r 31) room) (\n. memory (k n)) k"
  { unfold [disturbed_def]; intro; rewrite [stirred_quiet]; apply h12 }
  apply h1 "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "DIFF (r 31) room" "\n. memory (k n)" "k"
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { arith } { intro; have no "F" { arith }; absurd } { intro; apply h10 } { assumption } { assumption }
qed
