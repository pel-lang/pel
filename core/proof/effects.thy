define ghost i = i = 1000 \/ (40 < i /\ i < 50);
define passing i = scratch i \/ ghost i;

define rings (a:num) (h:num -> num) p = h p = 1 /\ h (p + 1) = a /\ h (p + 2) = 0 /\ h (p + 3) = 212;

define acts ask reply answer K f R W s (P:mach -> bool) =
  !X. (!s. P s ==> X s) ==> (!s. returns f R W s X ==> X s) ==>
    (!(r:num -> num) z c p (h:num -> num) nf vf. K p ==> ask R W r h ==>
      (!w v e y d m a b. reply R W r h w v e m ==> (!q. ~W q ==> m q = h q) ==> answer r v e w d ==>
        X (Mach w y d (p + 4) m a b)) ==>
      X (Mach r z c p h nf vf)) ==>
    X s;

define obeys ring ask reply answer R W s (P:mach -> bool) =
  !X. (!s. P s ==> X s) ==> (!s t. runs R W s t ==> X t ==> X s) ==>
    (!(r:num -> num) z c p (h:num -> num) nf vf. rings ring h p ==> ask R W r h ==>
      (!w v e y d m a b. reply R W r h w v e m ==> (!q. ~W q ==> m q = h q) ==> answer r v e w d ==>
        X (Mach w y d (p + 4) m a b)) ==>
      X (Mach r z c p h nf vf)) ==>
    X s;

theorem acts_leave: !ask reply answer K f R W s P. P s ==> acts ask reply answer K f R W s P
proof
  intro; unfold [acts_def]; intro; apply h2; assumption
qed

theorem acts_lift: !ask reply answer K f R W s P.
  returns f R W s (\t. acts ask reply answer K f R W t P) ==> acts ask reply answer K f R W s P
proof
  intro; unfold [acts_def]; intro; apply h3
  apply returns_weaken "f" "R" "W" "s" "\t. acts ask reply answer K f R W t P" "X" { intro; unfold_at h5 [acts_def]; apply h5 >> assumption } { assumption }
qed

theorem acts_follow: !Q ask reply answer K f R W s P.
  acts ask reply answer K f R W s Q ==> (!t. Q t ==> acts ask reply answer K f R W t P) ==>
  acts ask reply answer K f R W s P
proof
  intro; unfold_at h1 [acts_def]
  apply h1 "\t. acts ask reply answer K f R W t P"
  { assumption }
  { intro; apply acts_lift; assumption }
  { intro; unfold [acts_def]; intro; apply h8 { assumption } { assumption }
    intro; have next "acts ask reply answer K f R W (Mach w y d (p + 4) m a b) P" { apply h5 "w" "v" "e" >> assumption }
    unfold_at next [acts_def]; apply h12 >> assumption }
qed

theorem acts_ring: !ask reply answer K f R W r z c p h nf vf P. K p ==> ask R W r h ==>
  (!k w v e y d m a b. (!i. k i = r i) ==> reply R W k h w v e m ==> (!q. ~W q ==> m q = h q) ==> answer k v e w d ==>
    acts ask reply answer K f R W (Mach w y d (p + 4) m a b) P) ==>
  acts ask reply answer K f R W (Mach r z c p h nf vf) P
proof
  intro; unfold [acts_def]; intro; apply h6 { assumption } { assumption }
  intro; have next "acts ask reply answer K f R W (Mach w y d (p + 4) m a b) P" { apply h3 "r" "w" "v" "e" >> { assumption | { intro; simp } } }
  unfold_at next [acts_def]; apply h10 >> assumption
qed

theorem reaches_memory: !f R W s t. reaches f R W s t ==> !q. ~W q ==> memory t q = memory s q
proof
  apply reaches_induct
  { intro; simp }
  { intro; use mach_cases "s"
    have rest "memory t q = memory (step s f R W) q" { apply h1; assumption }
    note a go_memory "f x3" "R" "W" "x0" "x1" "x2" "x3" "x4" "q" "x5" "x6"
    have same "memory (go (f x3) R W x0 x1 x2 x3 x4 x5 x6) q = x4 q" { apply a; assumption }
    rewrite [rest, h3, step_def, same, memory_def] }
qed

theorem rings_kept: !W lo hi a h g p. untouched W lo hi ==> lo <= p ==> p + 4 <= hi ==>
  (!q. ~W q ==> g q = h q) ==> rings a h p ==> rings a g p
proof
  intro; unfold_at h1 [untouched_def]; unfold_at h5 [rings_def]; unfold [rings_def]
  have a "g p = h p" { apply h4; apply h1 >> arith }
  have b "g (p + 1) = h (p + 1)" { apply h4; apply h1 >> arith }
  have c "g (p + 2) = h (p + 2)" { apply h4; apply h1 >> arith }
  have d "g (p + 3) = h (p + 3)" { apply h4; apply h1 >> arith }
  rewrite [a, b, c, d]; conjs >> assumption
qed

define places ring (h:num -> num) lo hi q = lo <= q /\ q + 4 <= hi /\ rings ring h q;

theorem acts_obeys: !ring ask reply answer R W lo hi g s P.
  acts ask reply answer (places ring g lo hi) (within lo hi (fetch g)) R W s P ==>
  untouched W lo hi ==> (!q. ~W q ==> memory s q = g q) ==>
  obeys ring ask reply answer R W s P
proof
  intro; unfold_at h1 [acts_def]
  have all "(!q. ~W q ==> memory s q = g q) ==> obeys ring ask reply answer R W s P"
  { apply h1 "\s. (!q. ~W q ==> memory s q = g q) ==> obeys ring ask reply answer R W s P"
    { intro; unfold [obeys_def]; intro; apply h6; assumption }
    { intro; unfold_at h4 [returns_def]
      have there "obeys ring ask reply answer R W t P"
      { apply h6; intro
        have a "memory t q = memory s' q" { apply reaches_memory "within lo hi (fetch g)" "R" "W" >> assumption }
        rewrite [a]; apply h5; assumption }
      have ran "runs R W s' t"
      { note dyn reaches_runs "within lo hi (fetch g)" "R" "W" "s'" "t"
        apply dyn "g" { assumption } { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
      unfold [obeys_def]; intro
      unfold_at there [obeys_def]
      apply h8 "s'" "t" { assumption } { apply h10 >> assumption } }
    { intro; unfold_at h4 [places_def]; unfold_at h7 [memory_def]
      unfold [obeys_def]; intro
      apply h12
      { apply rings_kept "W" "lo" "hi" "ring" "g" "h" "p" >> assumption }
      { assumption }
      intro
      have next "obeys ring ask reply answer R W (Mach w y d (p + 4) m a b) P"
      { apply h6 "w" "v" "e" >> { assumption | { intro; rewrite [memory_def]; have e1 "m q = h q" { apply h14; assumption }; rewrite [e1]; apply h7; assumption } } }
      unfold_at next [obeys_def]; apply h16 >> assumption } }
  apply all; assumption
qed

define linux_answer (r:num -> num) v e (w:num -> num) (d:bool) =
  (e = 0 /\ v < 18446744073709547521 /\ w 0 = v \/ 0 < e /\ e < 4096 /\ v = 0 /\ w 0 + e = WORD) /\
  (!i. ~(i = 0) ==> ~ghost i ==> w i = r i) /\ w 1000 < r 1000;

define macos_answer (r:num -> num) v e (w:num -> num) (d:bool) =
  ((d <=> F) /\ e = 0 /\ v < WORD /\ w 0 = v \/ (d <=> T) /\ 0 < e /\ e < WORD /\ v = 0 /\ w 0 = e) /\
  (!i. ~(i = 0) ==> ~(i = 1) ==> ~(i = 18) ==> ~ghost i ==> w i = r i) /\ w 1000 < r 1000;

define handed (w:num -> num) v e (x:num -> num) =
  x 0 = v /\ x 1 = e /\ (!i. ~(i = 0) ==> ~(i = 1) ==> x i = w i);

theorem choose: !c n d m k f R W w y q h a b x P.
  f q = Ext (Csel 1 0 0 d n m c) ==> q + 4 < WORD ==>
  (if aholds c y x a b then aget 1 w n else aget 1 w m) = k ==>
  returns f R W (Mach (aput 1 w d k) y x (q + 4) h a b) P ==>
  returns f R W (Mach w y x q h a b) P
proof
  intro
  have pc "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have same "acs 1 0 0 (aget 1 w m) = aget 1 w m" { simp [acs_def] }
  apply enter "Ext (Csel 1 0 0 d n m c)" { assumption }
  rewrite [go_def, ago_def, pc, same, h3]; assumption
qed

theorem macos_tail: !f R W w y d q m a b r v e.
  f q = Ext (Csel 1 0 0 1 0 31 2) ==> f (q + 4) = Ext (Csel 1 0 0 0 31 0 2) ==> f (q + 8) = Ret ==>
  q + 12 < WORD ==> macos_answer r v e w d ==>
  returns f R W (Mach w y d q m a b) (\t. settles t (handed w v e) m (w 30))
proof
  intro; unfold_at h5 [macos_answer_def]
  have pb "f (q + 4 + 4) = Ret" { simp [add_assoc]; assumption }
  have none "MOD 0 WORD = 0" { apply within_word; simp [WORD_def] }
  have big "0 < WORD" { simp [WORD_def] }
  have ve "MOD v WORD = v" { apply within_word; cases h5 >> { assumption | arith } }
  have we "MOD e WORD = e" { apply within_word; cases h5 >> { assumption | arith } }
  have first "(if aholds 2 y d a b then aget 1 w 0 else aget 1 w 31) = e"
  { cases h5 >> simp [aholds_def, aget_def, alim_def, none, ve, we] }
  have second "(if aholds 2 y d a b then aget 1 (aput 1 w 1 e) 31 else aget 1 (aput 1 w 1 e) 0) = v"
  { cases h5 >> simp [aholds_def, aget_def, aput_def, UPDATE_def, alim_def, none, ve, we] }
  apply choose "2" "0" "1" "31" "e" { assumption } { arith } { assumption }
  apply choose "2" "31" "0" "0" "v" { assumption } { arith } { assumption }
  apply enter "Ret" { assumption }
  rewrite [go_def]
  apply leave
  rewrite [settles_def, handed_def, aput_def, alim_def, ve, we]
  conjs >> { simp [UPDATE_def] | { intro; simp [UPDATE_def]; ifs >> { assumption | arith } } }
qed

theorem choose_less: !d n m k f R W w y q h a b x P.
  f q = Ext (Csel 1 1 1 d n m 3) ==> q + 4 < WORD ==>
  (if x then DIFF WORD (aget 1 w m) else aget 1 w n) = k ==>
  returns f R W (Mach (aput 1 w d k) y x (q + 4) h a b) P ==>
  returns f R W (Mach w y x q h a b) P
proof
  intro
  have pc "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have same "(if aholds 3 y x a b then aget 1 w n else acs 1 1 1 (aget 1 w m)) = k"
  { cases "x:bool" >> { simp_at h3 []; simp [aholds_def, acs_def, alim_def] >> assumption } }
  apply enter "Ext (Csel 1 1 1 d n m 3)" { assumption }
  rewrite [go_def, ago_def, pc, same]; assumption
qed

theorem linux_tail: !f R W w y d q m a b r v e.
  f q = Ext (AddI 1 0 1 31 0 4095) ==> f (q + 4) = Ext (Csel 1 1 1 1 31 0 3) ==>
  f (q + 8) = Ext (Csel 1 0 0 0 0 31 3) ==> f (q + 12) = Ret ==>
  q + 16 < WORD ==> linux_answer r v e w d ==>
  returns f R W (Mach w y d q m a b) (\t. settles t (handed w v e) m (w 30))
proof
  intro; unfold_at h6 [linux_answer_def]
  have pa "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have pb "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
  have pc "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
  have low "MOD (w 0) WORD = w 0" { have big "WORD = 18446744073709551616" { simp [WORD_def] }; apply within_word; cases h6 >> arith }
  have carry "(alim 1 <= asum 1 0 (agetsp 1 w 0) 4095 F) = (0 < e)"
  { have big "WORD = 18446744073709551616" { simp [WORD_def] }; rewrite [agetsp_def, asum_def, alim_def]; simp [low]; cases h6 >> { simp >> arith } }
  have none "MOD 0 WORD = 0" { have big "WORD = 18446744073709551616" { simp [WORD_def] }; apply within_word; arith }
  have ve "MOD v WORD = v" { have big "WORD = 18446744073709551616" { simp [WORD_def] }; apply within_word; cases h6 >> arith }
  have we "MOD e WORD = e" { have big "WORD = 18446744073709551616" { simp [WORD_def] }; apply within_word; cases h6 >> arith }
  have own "aget 1 w 0 = w 0" { simp [aget_def, alim_def, low] }
  have last "f (q + 4 + 4) = Ext (Csel 1 0 0 0 0 31 3)" { simp [add_assoc]; assumption }
  have end "f (q + 4 + 4 + 4) = Ret" { simp [add_assoc]; assumption }
  have first "(if (0 < e) then DIFF WORD (aget 1 w 0) else aget 1 w 31) = e"
  { rewrite [own]; cases h6 >> { simp [aget_def, alim_def, none] >> { have big "WORD = 18446744073709551616" { simp [WORD_def] };  { diffs; arith } } } }
  have second "(if ~(0 < e) then aget 1 (aput 1 w 1 e) 0 else aget 1 (aput 1 w 1 e) 31) = v"
  { cases h6 >> simp [aget_def, aput_def, UPDATE_def, alim_def, none, low] }
  apply enter "Ext (AddI 1 0 1 31 0 4095)" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, carry, pa]
  simp
  apply choose_less "1" "31" "0" "e" { assumption } { arith } { assumption }
  apply choose "3" "0" "0" "31" "v" { assumption } { arith } { simp [aholds_def]; assumption }
  apply enter "Ret" { assumption }
  rewrite [go_def]
  apply leave
  rewrite [settles_def, handed_def, aput_def, alim_def, ve, we]
  conjs >> { simp [UPDATE_def] | { intro; simp [UPDATE_def]; ifs >> { assumption | arith } } }
qed

theorem ring_bytes: !a h p. loaded (Byte 1 (Byte a (Byte 0 (Byte 212 End)))) h p ==> rings a h p
proof
  intro; unfold_at h1 [loaded_def, add_assoc]; unfold [rings_def]
  conjs >> { assumption | { simp >> assumption } }
qed

theorem not_passing: !j. ~passing j ==> ~scratch j
proof
  intro; intro; have both "passing j" { unfold [passing_def]; left; assumption }; absurd
qed

theorem acts_pure: !ask reply answer K f R W s P. returns f R W s P ==> acts ask reply answer K f R W s P
proof
  intro; apply acts_lift
  apply returns_weaken "f" "R" "W" "s" "P" { intro; apply acts_leave; assumption } { assumption }
qed

define conforms_io ring ask reply answer (allowed:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> mach -> bool) image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> r 30 < WORD ==>
    untouched W p (p + extent image) ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    allowed R W r h ==>
    obeys ring ask reply answer R W (Mach r z c p h nf vf) (effect r h);

theorem implements_io: !n ring ask reply answer allowed effect image.
  extent image = n ==>
  (!R W r z c p h nf vf. aligned p ==> loaded image h p ==> p + n < WORD ==> r 30 < WORD ==> allowed R W r h ==>
    acts ask reply answer (places ring h p (p + n)) (within p (p + n) (fetch h)) R W (Mach r z c p h nf vf) (effect r h)) ==>
  conforms_io ring ask reply answer allowed effect image
proof
  intro; unfold [conforms_io_def]; rewrite [h1]; intro
  apply acts_obeys "ring" "ask" "reply" "answer" "R" "W" "p" "p + n" "h"
  { apply h2 >> assumption } { assumption } { intro; rewrite [memory_def] }
qed

define conforms_io_data ring ask reply answer (allowed:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> mach -> bool) image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> r 30 < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    allowed R W r h ==>
    obeys ring ask reply answer R W (Mach r z c p h nf vf) (effect r h);

theorem implements_io_data: !n ring ask reply answer allowed effect image.
  extent image = n ==>
  (!R W r z c p h nf vf. aligned p ==> loaded image h p ==> p + n < WORD ==> r 30 < WORD ==>
    untouched W p (p + n) ==> readable_image R p image ==> allowed R W r h ==>
    acts ask reply answer (places ring h p (p + n)) (within p (p + n) (fetch h)) R W (Mach r z c p h nf vf) (effect r h)) ==>
  conforms_io_data ring ask reply answer allowed effect image
proof
  intro; unfold [conforms_io_data_def]; rewrite [h1]; intro
  apply acts_obeys "ring" "ask" "reply" "answer" "R" "W" "p" "p + n" "h"
  { apply h2 >> assumption } { assumption } { intro; rewrite [memory_def] }
qed

theorem loosen: !loose t keep m q. settles t loose m q ==> (!u. loose u ==> keep u) ==> settles t keep m q
proof
  intro1; apply mach_induct; intro; unfold_at h1 [settles_def]; unfold [settles_def]
  conjs >> { assumption | { apply h2; assumption } }
qed

theorem lanes_same: !x u n k. (!i. 64 <= i ==> i < 576 ==> x i = u i) ==> n < 32 ==> k < 16 ==> lanes x n k = lanes u n k
proof
  intro; unfold [lanes_def, slice_def]; apply h1 >> arith
qed

theorem halves_same: !x u n. (!i. 64 <= i ==> i < 576 ==> x i = u i) ==> n < 32 ==>
  dget x n = dget u n /\ hget x n = hget u n
proof
  intro; note all lanes_same "x" "u" "n"
  have each "!k. k < 16 ==> lanes x n k = lanes u n k" { intro; apply all >> assumption }
  split >> { rewrite [dget_def, hget_def]; simp [each] }
qed

define answerable (ask:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) reply answer =
  !R W (r:num -> num) (h:num -> num). ask R W r h ==> 0 < r 1000 ==>
    ?(w:num -> num) v (d:bool) (m:num -> num). reply R W r h w v 0 m /\ (!q. ~W q ==> m q = h q) /\ answer r v 0 w d;

theorem calm_word: !(r:num -> num) (g:num -> num) i. ~ghost i ==>
  (if i = 1000 then 0 else if (40 < i /\ i < 50) then g i else r i) = r i
proof
  intro
  have a "~(i = 1000)" { intro; have q "ghost i" { unfold [ghost_def]; left; assumption }; absurd }
  have b "~(40 < i /\ i < 50)" { intro; have q "ghost i" { unfold [ghost_def]; right; split >> assumption }; absurd }
  simp
qed

theorem linux_able: !(r:num -> num) v (g:num -> num). 0 < r 1000 ==> v < 18446744073709547521 ==>
  ?w d. linux_answer r v 0 w d /\ (!i. 40 < i ==> i < 50 ==> w i = g i)
proof
  intro; exists "\i. if i = 0 then v else if i = 1000 then 0 else if (40 < i /\ i < 50) then g i else r i"; exists "F"
  rewrite [linux_answer_def]; conjs >> { { left; simp; assumption } | { left; simp } | { intro; simp; apply calm_word; assumption } | { intro; have a "~(i = 0)" { arith }; have b "~(i = 1000)" { arith }; simp } | { simp; assumption } }
qed

theorem macos_able: !(r:num -> num) v (g:num -> num). 0 < r 1000 ==> v < 18446744073709547521 ==>
  ?w d. macos_answer r v 0 w d /\ (!i. 40 < i ==> i < 50 ==> w i = g i)
proof
  intro; exists "\i. if i = 0 then v else if i = 1000 then 0 else if (40 < i /\ i < 50) then g i else r i"; exists "F"
  have big "v < WORD" { simp [WORD_def]; arith }
  rewrite [macos_answer_def]; conjs >> { { left; simp; assumption } | { left; simp } | { intro; simp; apply calm_word; assumption } | { intro; have a "~(i = 0)" { arith }; have b "~(i = 1000)" { arith }; simp } | { simp; assumption } }
qed

theorem wiped_live: !(mask:num -> bool) (h:num -> num). live mask h (\q. if mask q then 0 else h q)
proof
  intro; unfold [live_def, framed_def]; split
  { intro; simp }
  { intro; cases "(mask x):bool" { right; simp; arith } { left; simp } }
qed

theorem wiped_kept: !(mask:num -> bool) (W:num -> bool) (h:num -> num).
  (!q. mask q ==> W q) ==> !q. ~W q ==> (if mask q then 0 else h q) = h q
proof
  intro; have off "~mask q" { intro; have own "W q" { apply h1; assumption }; absurd }; simp
qed

theorem permitted: !W p n q. permits W p n ==> byte_in p n q ==> W q
proof
  intro; unfold_at h1 [permits_def]; unfold_at h2 [byte_in_def]
  obtain "?i. q = p + i" { exists "DIFF q p"; diffs; arith }
  have here "W (p + i)" { apply h1; arith }
  simp; assumption
qed

theorem veil_seal: !(H:num -> bool) mask G h m. live mask (veil H G h) m ==> (!x. mask x ==> ~H x) ==>
  veil H G (veil H h m) = m
proof
  intro; unfold_at h1 [live_def, framed_def]; ext; cases "H x"
  { have off "~mask x" { intro; have no "~H x" { apply h2; assumption }; absurd }
    have a "m x = veil H G h x" { apply h1; assumption }
    have b "veil H G h x = G x" { apply veil_in; assumption }
    have c "veil H G (veil H h m) x = G x" { apply veil_in; assumption }
    rewrite [a, b, c] }
  { have a "veil H G (veil H h m) x = veil H h m x" { apply veil_out; assumption }
    have b "veil H h m x = m x" { apply veil_out; assumption }
    rewrite [a, b] }
qed
