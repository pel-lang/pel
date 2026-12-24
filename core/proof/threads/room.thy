define block_need k Z N S (Rs:num -> bool) (Os:num -> bool) (H:num -> bool) (G:num -> num) R W (r:num -> num) (h:num -> num) =
  (ordinary (r 0) (r 1 * 8) h /\ clear H (r 0) (r 1 * 8) /\ (!x. Os x ==> R x /\ W x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ h x < 256) /\
   (!x. Rs x ==> R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~Os x) /\
   roomy H R W (r 31) N /\ tame H G /\ filed r /\ (!j. j < k ==> arg r j < WORD) /\ Z + 64 + 8192 <= N /\ Z + 64 + S <= N /\ S <= 98272 /\ MOD Z 16 = 0);

define block_done (Os:num -> bool) (Good:num -> (num -> num) -> bool) n (H:num -> bool) (G:num -> num) (r:num -> num) (h:num -> num) t =
  ?s z y g m nf vf. t = Mach s z y (r 30) (veil H g m) nf vf /\ s 0 = 0 /\ (!j. 15 <= j ==> ~scratch j ==> s j = r j) /\ still H (r 31) g G /\
    live (\x. byte_in (r 0) (r 1 * 8) x \/ Os x) h m /\ (!i. i < n ==> Good i m);

define always (Rs:num -> bool) (i:num) = Rs;

define owns n (Wp:num -> num -> bool) (Os:num -> bool) i x = (Wp i x \/ i = 0 /\ Os x /\ !k. k < n ==> ~Wp k x);

theorem owns_all: !n Wp Os x. 0 < n ==> Os x ==> ?k. k < n /\ owns n Wp Os k x
proof
  intro; by_cases "?k. k < n /\ Wp k x"
  { exists "k"; split { assumption } { unfold [owns_def]; left; assumption } }
  { exists "0"; split { assumption } { unfold [owns_def]; right; conjs { simp } { assumption } { intro; intro; have some "?k. k < n /\ Wp k x" { exists "k"; split >> assumption }; absurd } } }
qed

theorem owns_in: !n Wp Os i x. (!i x. i < n ==> Wp i x ==> Os x) ==> i < n ==> owns n Wp Os i x ==> Os x
proof intro; unfold_at h3 [owns_def]; cases h3 { apply h1 "i" >> assumption } { assumption } qed

theorem owns_apart: !n Wp Os i k x. (!i k x. i < n ==> k < n ==> ~(i = k) ==> Wp i x ==> ~Wp k x) ==> i < n ==> k < n ==> ~(i = k) ==> owns n Wp Os i x ==> ~owns n Wp Os k x
proof
  intro; intro; have a1 "owns n Wp Os i x" { assumption }; have a2 "owns n Wp Os k x" { assumption }; unfold_at a1 [owns_def]; unfold_at a2 [owns_def]
  have t1 "Wp i x \/ i = 0 /\ Os x /\ !k. k < n ==> ~Wp k x" { assumption }; have t2 "Wp k x \/ k = 0 /\ Os x /\ !k. k < n ==> ~Wp k x" { assumption }
  cases t1
  { have w "Wp i x" { assumption }; cases t2 { have no "~Wp k x" { apply h1 "i" >> assumption }; absurd } { have g "!k. k < n ==> ~Wp k x" { assumption }; have no "~Wp i x" { apply g; assumption }; absurd } }
  { have g "!k. k < n ==> ~Wp k x" { assumption }; cases t2 { have no "~Wp k x" { apply g; assumption }; absurd } { arith } }
qed

theorem even_less: !x y. MOD (x + y) 16 = 0 ==> MOD y 16 = 0 ==> MOD x 16 = 0
proof
  intro; have a "x + y = 16 * DIV (x + y) 16 + MOD (x + y) 16 /\ MOD (x + y) 16 < 16" { apply div_mod; arith }; have b "y = 16 * DIV y 16 + MOD y 16 /\ MOD y 16 < 16" { apply div_mod; arith }; cases a; cases b
  have le "DIV y 16 <= DIV (x + y) 16" { arith }; have d "DIV (x + y) 16 = DIV y 16 + DIFF (DIV (x + y) 16) (DIV y 16)" { apply arith_diff_ge; assumption }
  apply arith_mod "x" "16" "DIFF (DIV (x + y) 16) (DIV y 16)" "0" >> arith
qed

theorem roomy_stacked: !H R W s N a D Z. roomy H R W s N ==> s = a + 64 + Z ==> N = D + 64 + Z ==> !x. stacked a D Z x ==> H x /\ R x /\ W x
proof
  intro; unfold_at h1 [roomy_def]; have us "usable H R W (DIFF s N) N" { assumption }; unfold_at us [usable_def]
  have us2 "!x. DIFF s N <= x ==> x < DIFF s N + N ==> H x /\ R x /\ W x" { assumption }; have dn "s = N + DIFF s N" { apply arith_diff_ge; assumption }
  have s1 "stacked a D Z x" { assumption }; unfold_at s1 [stacked_def]; apply us2 >> arith
qed

theorem from_offset: !(P:num -> bool) a n x. (!i. i < n ==> P (a + i)) ==> a <= x ==> x < a + n ==> P x
proof
  intro; obtain "?i. x = a + i" { exists "DIFF x a"; apply arith_diff_ge; assumption }
  have e "x = a + i" { assumption }; have z "P (a + i)" { apply h1; arith }; rewrite [e]; assumption
qed

theorem byte_offset: !(h:num -> num) a n x. (!i. i < n ==> h (a + i) < 256) ==> a <= x ==> x < a + n ==> h x < 256
proof
  intro; obtain "?i. x = a + i" { exists "DIFF x a"; apply arith_diff_ge; assumption }
  have e "x = a + i" { assumption }; have z "h (a + i) < 256" { apply h1; arith }; rewrite [e]; assumption
qed

theorem clear_byte: !H a n. clear H a n ==> !x. byte_in a n x ==> ~H x
proof intro; intro; unfold_at h1 [clear_def]; unfold_at h2 [byte_in_def]; have y "!x. a <= x ==> x < a + n ==> ~H x" { assumption }; have z "~H x" { apply y >> assumption }; absurd qed

theorem veil_whole: !(H:num -> bool) (m:num -> num) (G:num -> num) (h:num -> num). veil H (\x. if H x then m x else G x) (\x. if H x then h x else m x) = m
proof intro; ext; rewrite [veil_def]; by_cases "H x" { simp [h1] } { simp [h1] } qed

theorem block_roster: !k n Z N S Rs Os Wn H G R W r h L a D. block_need k Z N S Rs Os H G R W r h ==> DIV (r 1) 16384 = L ==> r 31 = a + 64 + Z ==> N = D + 64 + Z ==> 8 * k <= Z ==>
  (!i x. i < n ==> Wn i x ==> Os x) ==> (!i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Wn k x) ==>
  roster (r 0) L n a D Z k R W (part_sees (a + 64) k (always Rs)) Wn (veil H G h)
proof
  intro; unfold_at h1 [block_need_def]
  have sk "!x. stacked a D Z x ==> H x /\ R x /\ W x" { apply roomy_stacked "H" "R" "W" "r 31" "N" >> assumption }
  have wl "L * 16384 <= r 1" { have b "r 1 = 16384 * DIV (r 1) 16384 + MOD (r 1) 16384 /\ MOD (r 1) 16384 < 16384" { apply div_mod; arith }; cases b; arith }
  have pr "!x. plot (r 0) L x ==> byte_in (r 0) (r 1 * 8) x" { intro; have s1 "plot (r 0) L x" { assumption }; unfold_at s1 [plot_def]; unfold [byte_in_def]; split >> arith }
  have cl "clear H (r 0) (r 1 * 8)" { assumption }; have c1 "!x. byte_in (r 0) (r 1 * 8) x ==> ~H x" { apply clear_byte; assumption }
  have np "!x. H x ==> ~plot (r 0) L x" { intro; intro; have a1 "~H x" { apply c1; apply pr; assumption }; absurd }
  have tm "tame H G" { assumption }; unfold_at tm [tame_def]; have tm2 "!x. H x ==> G x < 256" { assumption }
  have vo "!x. ~H x ==> veil H G h x = h x" { intro; apply veil_out; assumption }
  have vin "!x. H x ==> veil H G h x = G x" { intro; apply veil_in; assumption }
  have ord "ordinary (r 0) (r 1 * 8) h" { assumption }; unfold_at ord [ordinary_def]; have ob "!i. i < r 1 * 8 ==> h (r 0 + i) < 256" { assumption }
  have os "!x. Os x ==> R x /\ W x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ h x < 256" { assumption }
  have rs "!x. Rs x ==> R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~Os x" { assumption }
  have wo "!i x. i < n ==> Wn i x ==> Os x" { assumption }; have wa "!i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Wn k x" { assumption }
  have slot "!x. a + 64 <= x ==> x < a + 64 + 8 * k ==> stacked a D Z x" { intro; unfold [stacked_def]; split >> arith }
  unfold [roster_def]; conjs
  { intro; have a1 "H x /\ R x /\ W x" { apply sk; assumption }; cases a1; conjs { assumption } { assumption } { apply np; assumption } { have e "veil H G h x = G x" { apply vin; assumption }; rewrite [e]; apply tm2; assumption } }
  { intro; have a1 "byte_in (r 0) (r 1 * 8) x" { apply pr; assumption }; have e "veil H G h x = h x" { apply vo; apply c1; assumption }; rewrite [e]; unfold_at a1 [byte_in_def]
    apply byte_offset "h" "r 0" "r 1 * 8" >> assumption }
  { intro; have s1 "part_sees (a + 64) k (always Rs) i x" { assumption }; unfold_at s1 [part_sees_def, always_def]; have two "(a + 64 <= x /\ x < a + 64 + 8 * k) \/ Rs x" { assumption }; cases two
    { have a1 "H x /\ R x /\ W x" { apply sk; apply slot >> assumption }; cases a1; conjs { assumption } { apply np; assumption } { left; split >> assumption } }
    { have a1 "R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~Os x" { apply rs; assumption }; cases a1; conjs { assumption } { intro; have z "byte_in (r 0) (r 1 * 8) x" { apply pr; assumption }; absurd } { right; intro; have z "H x /\ R x /\ W x" { apply sk; assumption }; cases z; absurd } } }
  { intro; have a0 "Os x" { apply wo "i" >> assumption }; have a1 "R x /\ W x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ h x < 256" { apply os; assumption }; cases a1
    conjs { assumption } { assumption } { intro; have z "byte_in (r 0) (r 1 * 8) x" { apply pr; assumption }; absurd } { intro; have z "H x /\ R x /\ W x" { apply sk; assumption }; cases z; absurd } }
  { intro; have a0 "Os x" { apply wo "i" >> assumption }; have a1 "R x /\ W x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ h x < 256" { apply os; assumption }; cases a1; split
    { intro; have s1 "part_sees (a + 64) k (always Rs) k' x" { assumption }; unfold_at s1 [part_sees_def, always_def]; have two "(a + 64 <= x /\ x < a + 64 + 8 * k) \/ Rs x" { assumption }; cases two
      { have z "H x /\ R x /\ W x" { apply sk; apply slot >> assumption }; cases z; absurd } { have z "R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~Os x" { apply rs; assumption }; cases z; absurd } }
    { apply wa "i" >> assumption } }
qed

theorem local_more: !n Rs Rn Wn Good. local_good n Rs Wn Good ==> (!i x. i < n ==> Rs i x ==> Rn i x) ==> local_good n Rn Wn Good
proof
  intro; unfold_at h1 [local_good_def]; unfold [local_good_def]; intro; apply h1 "i" "g" { assumption } { assumption }
  { intro; apply h5; have two "Rs i x \/ Wn i x" { assumption }; cases two { left; apply h2 >> assumption } { right; assumption } }
qed

theorem block_whole: !f act p d1 d2 ds df L k n Z N S id Rs Os Wn Good H G RP WP kr kz kc kn kv R W e off r z c h nf vf.
  hall f act p d1 d2 ds df (r 0) L kr ==> team_in f e k Z id off ==> team_out f e k Z ==> e + 4 * k + 44 < WORD ==> WADD (e + 4 * k + 24) off = p ==> 3 <= k ==> k <= 20 ==> id < 16 ==> 8 * k + 8 <= Z ==>
  DIV (r 1) 16384 = L ==> camp (r 0) L RP WP ==> arg r (DIFF k 1) = n ==> block_need k Z N S Rs Os H G R W r h ==>
  (!i x. i < n ==> Wn i x ==> Os x) ==> (!i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Wn k x) ==> local_good n (always Rs) Wn Good ==>
  (!o g. MOD o 16 = 0 ==> o + 8 * k < WORD ==> (!j. j < k ==> load 8 g (o + 8 * j) = arg r j) ==> (!x. o <= x ==> x < o + 8 * k ==> g x < 256) ==> (!i x. i < n ==> o <= x ==> x < o + 8 * k ==> ~Wn i x) ==>
    (!x. Rs x \/ Os x ==> g x = h x) ==> run_good f (p + 288) n (o + id) S (part_sees o k (always Rs)) Wn Good g) ==>
  weaves f act (tent (r 0) L (kids p kr kz kc kn kv) RP WP) R W (Mach r z c e (veil H G h) nf vf) (block_done Os Good n H G r h)
proof
  intro; have bn "block_need k Z N S Rs Os H G R W r h" { assumption }; have bn2 "block_need k Z N S Rs Os H G R W r h" { assumption }; unfold_at bn [block_need_def]
  have ry "roomy H R W (r 31) N" { assumption }; unfold_at ry [roomy_def]
  obtain "?a. r 31 = a + 64 + Z" { exists "DIFF (r 31) (64 + Z)"; have q "r 31 = 64 + Z + DIFF (r 31) (64 + Z)" { apply arith_diff_ge; arith }; arith }
  obtain "?D. N = D + 64 + Z" { exists "DIFF N (64 + Z)"; have q "N = 64 + Z + DIFF N (64 + Z)" { apply arith_diff_ge; arith }; arith }
  have r31 "r 31 = a + 64 + Z" { assumption }; have nd "N = D + 64 + Z" { assumption }
  have m31 "MOD (r 31) 16 = 0" { assumption }; have a64 "MOD (a + 64) 16 = 0" { apply even_less "a + 64" "Z" { have q "a + 64 + Z = r 31" { arith }; rewrite [q]; assumption } { assumption } }
  have a0 "MOD a 16 = 0" { apply even_less "a" "64" { assumption } { simp } }
  have ro "roster (r 0) L n a D Z k R W (part_sees (a + 64) k (always Rs)) Wn (veil H G h)" { apply block_roster "k" "n" "Z" "N" "S" "Rs" "Os" >> { assumption | arith } }
  have ro2 "roster (r 0) L n a D Z k R W (part_sees (a + 64) k (always Rs)) Wn (veil H G h)" { assumption }; unfold_at ro2 [roster_def]
  have wst "!i x. i < n ==> Wn i x ==> R x /\ W x /\ ~plot (r 0) L x /\ ~stacked a D Z x" { assumption }
  have sk "!x. stacked a D Z x ==> H x /\ R x /\ W x" { apply roomy_stacked "H" "R" "W" "r 31" "N" >> assumption }
  have os "!x. Os x ==> R x /\ W x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ h x < 256" { assumption }
  have rs "!x. Rs x ==> R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~Os x" { assumption }; have wo "!i x. i < n ==> Wn i x ==> Os x" { assumption }
  have vo "!x. ~H x ==> veil H G h x = h x" { intro; apply veil_out; assumption }; have vin "!x. H x ==> veil H G h x = G x" { intro; apply veil_in; assumption }
  have lg "local_good n (always Rs) Wn Good" { assumption }
  apply follow_w "team_end r (r 0) L n a D Z Wn Good (veil H G h)"
  { apply team_runs "f" "act" "p" "d1" "d2" "ds" "df" "r 0" "L" "n" "a" "D" "Z" "k" "RP" "WP" "part_sees (a + 64) k (always Rs)" "Wn" "S" "Good" "kr" "kz" "kc" "kn" "kv" "R" "W" "e" "off" "id"
    { unfold [crewing_def]; conjs { assumption } { assumption } { apply local_more "n" "always Rs" { assumption } { intro; unfold [part_sees_def]; right; assumption } } }
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { simp } { assumption } { assumption } { assumption } { arith } { assumption } { assumption } { arith } { arith } { arith } { assumption } { assumption }
    { intro; have g0 "!o g. MOD o 16 = 0 ==> o + 8 * k < WORD ==> (!j. j < k ==> load 8 g (o + 8 * j) = arg r j) ==> (!x. o <= x ==> x < o + 8 * k ==> g x < 256) ==> (!i x. i < n ==> o <= x ==> x < o + 8 * k ==> ~Wn i x) ==> (!x. Rs x \/ Os x ==> g x = h x) ==> run_good f (p + 288) n (o + id) S (part_sees o k (always Rs)) Wn Good g" { assumption }
      apply g0 { assumption } { arith } { assumption } { assumption }
      { intro; intro; have z "R x /\ W x /\ ~plot (r 0) L x /\ ~stacked a D Z x" { apply wst "i" >> assumption }; cases z; have z2 "stacked a D Z x" { unfold [stacked_def]; split >> arith }; absurd }
      { intro; have nh "~H x" { have two "Rs x \/ Os x" { assumption }; cases two { have z "R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~Os x" { apply rs; assumption }; cases z; assumption } { have z "R x /\ W x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ h x < 256" { apply os; assumption }; cases z; assumption } }
        have b1 "g x = veil H G h x" { have q "!x. ~stacked a D Z x ==> g x = veil H G h x" { assumption }; apply q; intro; have q2 "H x /\ R x /\ W x" { apply sk; assumption }; cases q2; absurd }; rewrite [b1]; apply vo; assumption } } }
  intro; have te "team_end r (r 0) L n a D Z Wn Good (veil H G h) t" { assumption }; unfold_at te [team_end_def]
  have all "!i. i < n ==> Good i m" { assumption }
  have same "!x. (!i. i < n ==> ~Wn i x) ==> ~plot (r 0) L x ==> ~stacked a D Z x ==> m x = veil H G h x" { assumption }; have by "!x. veil H G h x < 256 ==> m x < 256" { assumption }
  have tm "tame H G" { assumption }; unfold_at tm [tame_def]; have tm2 "!x. H x ==> G x < 256" { assumption }
  have cl "clear H (r 0) (r 1 * 8)" { assumption }; have c1 "!x. byte_in (r 0) (r 1 * 8) x ==> ~H x" { apply clear_byte; assumption }
  have c3 "!x. Os x ==> ~H x" { intro; have z "R x /\ W x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ h x < 256" { apply os; assumption }; cases z; absurd }
  have wl "L * 16384 <= r 1" { have b "r 1 = 16384 * DIV (r 1) 16384 + MOD (r 1) 16384 /\ MOD (r 1) 16384 < 16384" { apply div_mod; arith }; cases b; arith }
  have pr "!x. plot (r 0) L x ==> byte_in (r 0) (r 1 * 8) x" { intro; have s1 "plot (r 0) L x" { assumption }; unfold_at s1 [plot_def]; unfold [byte_in_def]; split >> arith }
  have kept1 "!x. ~byte_in (r 0) (r 1 * 8) x ==> ~Os x ==> ~stacked a D Z x ==> m x = veil H G h x"
  { intro; apply same { intro; intro; have z "Os x" { apply wo "i" >> assumption }; absurd } { intro; have z "byte_in (r 0) (r 1 * 8) x" { apply pr; assumption }; absurd } { assumption } }
  apply leave_w; unfold [block_done_def]; exists "s"; exists "z"; exists "y"; exists "\x. if H x then m x else G x"; exists "\x. if H x then h x else m x"; exists "nf"; exists "vf"; conjs
  { have e "veil H (\x. if H x then m x else G x) (\x. if H x then h x else m x) = m" { apply veil_whole }; rewrite [e]; assumption }
  { assumption } { assumption }
  { unfold [still_def]; split
    { intro; by_cases "H x" { have hx "H x" { assumption }; have e "m x = G x" { have e1 "m x = veil H G h x" { apply kept1 { intro; have z "~H x" { apply c1; assumption }; absurd } { intro; have z "~H x" { apply c3; assumption }; absurd } { intro; have z "stacked a D Z x" { assumption }; unfold_at z [stacked_def]; arith } }; rewrite [e1]; apply vin; assumption }; simp [hx, e] }
      { have hx "~H x" { assumption }; simp [hx] } }
    { unfold [tame_def]; intro; have hx "H x" { assumption }; have z "m x < 256" { apply by; have e "veil H G h x = G x" { apply vin; assumption }; rewrite [e]; apply tm2; assumption }; simp [hx, z] } }
  { have ord "ordinary (r 0) (r 1 * 8) h" { assumption }; unfold_at ord [ordinary_def]; have ob "!i. i < r 1 * 8 ==> h (r 0 + i) < 256" { assumption }
    have hb "!x. byte_in (r 0) (r 1 * 8) x \/ Os x ==> h x < 256" { intro; have two "byte_in (r 0) (r 1 * 8) x \/ Os x" { assumption }; cases two { have s1 "byte_in (r 0) (r 1 * 8) x" { assumption }; unfold_at s1 [byte_in_def]; apply byte_offset "h" "r 0" "r 1 * 8" >> assumption } { have z "R x /\ W x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ h x < 256" { apply os; assumption }; cases z; assumption } }
    have quiet "!x. ~(byte_in (r 0) (r 1 * 8) x \/ Os x) ==> (if H x then h x else m x) = h x"
    { intro; by_cases "H x" { have hx "H x" { assumption }; simp [hx] } { have hx "~H x" { assumption }; have e "m x = h x" { have e1 "m x = veil H G h x" { apply kept1 { intro; have z "byte_in (r 0) (r 1 * 8) x \/ Os x" { left; assumption }; absurd } { intro; have z "byte_in (r 0) (r 1 * 8) x \/ Os x" { right; assumption }; absurd } { intro; have z "H x /\ R x /\ W x" { apply sk; assumption }; cases z; absurd } }; rewrite [e1]; apply vo; assumption }; simp [hx, e] } }
    unfold [live_def, framed_def]; split { assumption }
    { intro; by_cases "byte_in (r 0) (r 1 * 8) x \/ Os x"
      { right; have a1 "byte_in (r 0) (r 1 * 8) x \/ Os x" { assumption }; have hx "~H x" { cases a1 { apply c1; assumption } { apply c3; assumption } }; have z "m x < 256" { apply by; have e "veil H G h x = h x" { apply vo; assumption }; rewrite [e]; apply hb; assumption }; simp [hx, z] }
      { left; apply quiet; assumption } } }
  { intro; have one "Good i m" { apply all; assumption }; unfold_at lg [local_good_def]; have g3 "!i g h. i < n ==> Good i g ==> (!x. always Rs i x \/ Wn i x ==> h x = g x) ==> Good i h" { assumption }
    apply g3 "i" "m" { assumption } { assumption }
    { intro; have two "always Rs i x \/ Wn i x" { assumption }; have hx "~H x" { cases two { have q "always Rs i x" { assumption }; unfold_at q [always_def]; have z "R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~Os x" { apply rs; assumption }; cases z; assumption } { apply c3; apply wo "i" >> assumption } }; simp [hx] } }
qed

define spread n (Wn:num -> num -> bool) = !i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Wn k x;

theorem chain_runs: !(lo:num -> num) (hi:num -> num) top i. (!k. k < top ==> lo k <= hi k) ==> (!k. 1 <= k ==> k < top ==> hi (DIFF k 1) <= lo k) ==> !j. i + j + 1 < top ==> hi i <= lo (i + j + 1)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; apply num_induct
  { intro; have g "hi (DIFF (i + 0 + 1) 1) <= lo (i + 0 + 1)" { apply h2 >> arith }; have e "DIFF (i + 0 + 1) 1 = i" { apply arith_diff; arith }; unfold_at g [e]; assumption }
  { intro; have a "SUC n = n + 1" { arith }; rewrite [a]; have a2 "i + SUC n + 1 < top" { assumption }; unfold_at a2 [a]; have b "hi i <= lo (i + n + 1)" { apply h3; arith }
    have c "lo (i + n + 1) <= hi (i + n + 1)" { apply h1; arith }
    have d "hi (DIFF (i + (n + 1) + 1) 1) <= lo (i + (n + 1) + 1)" { apply h2 >> arith }; have e "DIFF (i + (n + 1) + 1) 1 = i + n + 1" { apply arith_diff; arith }; unfold_at d [e]; arith }
qed

theorem chain_later: !(lo:num -> num) (hi:num -> num) n i k. (!k. k < n ==> lo k <= hi k) ==> (!k. 1 <= k ==> k < n ==> hi (DIFF k 1) <= lo k) ==> i < k ==> k < n ==> hi i <= lo k
proof
  intro; have g "!j. i + j + 1 < n ==> hi i <= lo (i + j + 1)" { apply chain_runs >> assumption }
  have e "k = i + DIFF k (i + 1) + 1" { have y "k = i + 1 + DIFF k (i + 1)" { apply arith_diff_ge; arith }; arith }
  have f "hi i <= lo (i + DIFF k (i + 1) + 1)" { apply g; arith }; have e2 "i + DIFF k (i + 1) + 1 = k" { arith }; unfold_at f [e2]; assumption
qed

theorem chain_apart: !(lo:num -> num) (hi:num -> num) n i k x. (!k. k < n ==> lo k <= hi k) ==> (!k. 1 <= k ==> k < n ==> hi (DIFF k 1) <= lo k) ==> i < n ==> k < n ==> ~(i = k) ==>
  lo i <= x ==> x < hi i ==> lo k <= x ==> x < hi k ==> F
proof
  intro; by_cases "i < k"
  { have g "hi i <= lo k" { apply chain_later "lo" "hi" "n" >> assumption }; arith }
  { have g "hi k <= lo i" { apply chain_later "lo" "hi" "n" >> { assumption | arith } }; arith }
qed

theorem owns_spread: !n Wp Ou. spread n Wp ==> spread n (owns n Wp Ou)
proof intro; unfold_at h1 [spread_def]; unfold [spread_def]; intro1; intro1; intro1; intro1; intro1; intro1; intro1; apply owns_apart "n" "Wp" "Ou" "i" >> assumption qed

theorem target_in: !t n l i x. n * 8 <= l ==> i < n ==> part_sets t i x ==> byte_in t l x
proof intro; unfold_at h3 [part_sets_def]; unfold [byte_in_def]; split >> arith qed

theorem target_spread: !t n Wr (Ou:num -> bool) l. spread n Wr ==> (!i x. i < n ==> Wr i x ==> Ou x) ==> n * 8 <= l ==> (!x. Ou x ==> ~byte_in t l x) ==> spread n (gives_too t Wr)
proof
  intro; unfold_at h1 [spread_def]; unfold [spread_def]; intro; intro
  have a1 "gives_too t Wr i x" { assumption }; have a2 "gives_too t Wr k x" { assumption }; unfold_at a1 [gives_too_def]; unfold_at a2 [gives_too_def]
  have t1 "part_sets t i x \/ Wr i x" { assumption }; have t2 "part_sets t k x \/ Wr k x" { assumption }
  have far "!i k. i < n ==> k < n ==> part_sets t i x ==> Wr k x ==> F" { intro; have b "byte_in t l x" { apply target_in "t" "n" "l" "i'" >> assumption }; have o "Ou x" { apply h2 "k'" >> assumption }; have no "~byte_in t l x" { apply h4; assumption }; absurd }
  cases t1
  { cases t2 { have p1 "part_sets t i x" { assumption }; have p2 "part_sets t k x" { assumption }; unfold_at p1 [part_sets_def]; unfold_at p2 [part_sets_def]; have q "i < k \/ k < i" { by_cases "i < k" { left; assumption } { right; arith } }; cases q >> arith }
    { apply far "i" "k" >> assumption } }
  { cases t2 { apply far "k" "i" >> assumption } { have no "~Wr k x" { apply h1 "i" >> assumption }; absurd } }
qed

theorem block_plain: !f act p d1 d2 ds df L m k n Z N S Rs Ou Wr Fact H G RP WP kr kz kc kn kv R W e off pq offp r z c h nf vf.
  hall f act p d1 d2 ds df (r 0) L kr ==> team_in f e k Z 0 off ==> team_out f e k Z ==> e + 4 * k + 44 < WORD ==> WADD (e + 4 * k + 24) off = p ==>
  run_in f (p + 288) m offp ==> run_end f (p + 288) m ==> p + 288 + 4 * m + 40 < WORD ==> WADD (p + 288 + 4 * m + 24) offp = pq ==> k = m + 3 ==> k <= 20 ==> 8 * k + 8 <= Z ==>
  DIV (r 1) 16384 = L ==> camp (r 0) L RP WP ==> arg r (m + 2) = n ==> block_need k Z N (S + 32) Rs Ou H G R W r h ==>
  (!i x. i < n ==> Wr i x ==> Ou x) ==> spread n Wr ==> fact_local n (always Rs) (owns n Wr Ou) Fact ==>
  (!g. (!x. Rs x ==> g x = h x) ==> (!x. Ou x ==> g x = h x) ==> piece_good f pq m n S (always Rs) (owns n Wr Ou) Fact (arg r) g) ==>
  weaves f act (tent (r 0) L (kids p kr kz kc kn kv) RP WP) R W (Mach r z c e (veil H G h) nf vf) (block_done Ou (any_value Fact) n H G r h)
proof
  intro; have bn "block_need k Z N (S + 32) Rs Ou H G R W r h" { assumption }; unfold_at bn [block_need_def]; have wr "!j. j < k ==> arg r j < WORD" { assumption }
  have k1 "DIFF k 1 = m + 2" { apply arith_diff; arith }; have nw "n < WORD" { have y "arg r (m + 2) < WORD" { apply wr; arith }; have e "arg r (m + 2) = n" { assumption }; unfold_at y [e]; assumption }
  have sp "spread n (owns n Wr Ou)" { apply owns_spread; assumption }; unfold_at sp [spread_def]
  apply block_whole "f" "act" "p" "d1" "d2" "ds" "df" "L" "k" "n" "Z" "N" "S + 32" "0" "Rs" "Ou" "owns n Wr Ou" "any_value Fact" "H" "G" "RP" "WP" "kr" "kz" "kc" "kn" "kv" "R" "W" "e" "off"
    { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption } { arith } { assumption } { assumption } { assumption } { rewrite [k1]; assumption } { assumption }
    { intro; apply owns_in "n" "Wr" "Ou" "i" >> assumption } { assumption }
    { apply any_local "n" "always Rs" "always Rs" { intro; assumption } { assumption } }
  intro; have o0 "o + 0 = o" { arith }; rewrite [o0]
  have pg "piece_good f pq m n S (always Rs) (owns n Wr Ou) Fact (arg r) g" { have y "!g. (!x. Rs x ==> g x = h x) ==> (!x. Ou x ==> g x = h x) ==> piece_good f pq m n S (always Rs) (owns n Wr Ou) Fact (arg r) g" { assumption }; have eq "!x. Rs x \/ Ou x ==> g x = h x" { assumption }
    apply y { intro; apply eq; left; assumption } { intro; apply eq; right; assumption } }
  apply run_plain "f" "p + 288" "m" "k" "offp" "pq" "n" "o" "S" "always Rs" "owns n Wr Ou" "Fact" "arg r" >> { assumption | arith }
qed

theorem block_target: !f act p d1 d2 ds df L m k n t l Z N S Rs Ou Wr Fact H G RP WP kr kz kc kn kv R W e off pq offp r z c h nf vf.
  hall f act p d1 d2 ds df (r 0) L kr ==> team_in f e k Z 0 off ==> team_out f e k Z ==> e + 4 * k + 44 < WORD ==> WADD (e + 4 * k + 24) off = p ==>
  run_in f (p + 288) m offp ==> run_out f (p + 288) m ==> p + 288 + 4 * m + 52 < WORD ==> WADD (p + 288 + 4 * m + 24) offp = pq ==> k = m + 5 ==> k <= 20 ==> 8 * k + 8 <= Z ==>
  DIV (r 1) 16384 = L ==> camp (r 0) L RP WP ==> arg r (m + 4) = n ==> arg r (m + 2) = t ==> n * 8 <= l ==> t + l < WORD ==> block_need k Z N (S + 32) Rs (\x. Ou x \/ byte_in t l x) H G R W r h ==>
  (!i x. i < n ==> Wr i x ==> Ou x) ==> spread n Wr ==> (!x. Ou x ==> ~byte_in t l x) ==> fact_local n (always Rs) (owns n Wr Ou) Fact ==>
  (!g. (!x. Rs x ==> g x = h x) ==> (!x. Ou x ==> g x = h x) ==> piece_good f pq m n S (always Rs) (owns n Wr Ou) Fact (arg r) g) ==>
  weaves f act (tent (r 0) L (kids p kr kz kc kn kv) RP WP) R W (Mach r z c e (veil H G h) nf vf) (block_done (\x. Ou x \/ byte_in t l x) (put_value t Fact) n H G r h)
proof
  intro; have bn "block_need k Z N (S + 32) Rs (\x. Ou x \/ byte_in t l x) H G R W r h" { assumption }; unfold_at bn [block_need_def]; have wr "!j. j < k ==> arg r j < WORD" { assumption }
  have k1 "DIFF k 1 = m + 4" { apply arith_diff; arith }; have nw "n < WORD" { have y "arg r (m + 4) < WORD" { apply wr; arith }; have e "arg r (m + 4) = n" { assumption }; unfold_at y [e]; assumption }
  have et "arg r (m + 2) = t" { assumption }; have far "!x. Ou x ==> ~byte_in t l x" { assumption }
  have oin "!i x. i < n ==> owns n Wr Ou i x ==> Ou x" { intro; apply owns_in "n" "Wr" "Ou" "i" >> assumption }
  have os "spread n (owns n Wr Ou)" { apply owns_spread; assumption }
  have sp "spread n (gives_too t (owns n Wr Ou))" { apply target_spread "t" "n" "owns n Wr Ou" "Ou" "l" >> assumption }; unfold_at sp [spread_def]
  have rs "!x. Rs x ==> R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~(Ou x \/ byte_in t l x)" { assumption }
  apply block_whole "f" "act" "p" "d1" "d2" "ds" "df" "L" "k" "n" "Z" "N" "S + 32" "0" "Rs" "\x. Ou x \/ byte_in t l x" "gives_too t (owns n Wr Ou)" "put_value t Fact" "H" "G" "RP" "WP" "kr" "kz" "kc" "kn" "kv" "R" "W" "e" "off"
    { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption } { arith } { assumption } { assumption } { assumption } { rewrite [k1]; assumption } { assumption }
    { intro; have g "gives_too t (owns n Wr Ou) i x" { assumption }; unfold_at g [gives_too_def]; have two "part_sets t i x \/ owns n Wr Ou i x" { assumption }; cases two { right; apply target_in "t" "n" "l" "i" >> assumption } { left; apply oin "i" >> assumption } } { assumption }
    { apply value_local "n" "always Rs" "t" "always Rs" { intro; assumption } { assumption } }
  intro; have o0 "o + 0 = o" { arith }; rewrite [o0]
  have eq "!x. Rs x \/ Ou x \/ byte_in t l x ==> g x = h x" { assumption }
  have pg "piece_good f pq m n S (always Rs) (owns n Wr Ou) Fact (arg r) g" { have y "!g. (!x. Rs x ==> g x = h x) ==> (!x. Ou x ==> g x = h x) ==> piece_good f pq m n S (always Rs) (owns n Wr Ou) Fact (arg r) g" { assumption }
    apply y { intro; apply eq; left; assumption } { intro; apply eq; right; left; assumption } }
  have go "run_good f (p + 288) n o (S + 32) (part_sees o k (always Rs)) (gives_too (arg r (m + 2)) (owns n Wr Ou)) (put_value (arg r (m + 2)) Fact) g"
  { apply run_part "f" "p + 288" "m" "k" "offp" "pq" "n" "o" "S" "always Rs" "owns n Wr Ou" "Fact" "arg r"
      >> { assumption | arith | { rewrite [et]; arith } | { rewrite [et]; assumption } |
        { rewrite [et]; intro; have b "byte_in t l x" { apply target_in "t" "n" "l" "i" >> assumption }; split
          { intro; have a "always Rs i x" { assumption }; unfold_at a [always_def]; have z "R x /\ ~H x /\ ~byte_in (r 0) (r 1 * 8) x /\ ~(Ou x \/ byte_in t l x)" { apply rs; assumption }; cases z; have w "Ou x \/ byte_in t l x" { right; assumption }; absurd }
          { intro; have a "Ou x" { apply oin "i" >> assumption }; have no "~byte_in t l x" { apply far; assumption }; absurd } } } }
  unfold_at go [et]; assumption
qed
