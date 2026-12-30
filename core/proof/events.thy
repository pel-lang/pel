datatype journal = NoEvents | Replied journal (num -> num) (num -> num) num num (num -> num);

define credited (r:num -> num) = UPDATE r 1000 (r 1000 + 1);

define monitored (r:num -> num) = r;

define responds ask reply answer (R:num -> bool) (W:num -> bool) =
  !(r:num -> num) (h:num -> num). ask R W r h ==>
    ?w v e m d. reply R W r h w v e m /\ (!q. ~W q ==> m q = h q) /\ answer (credited r) v e w d;

define funded (pay:(num -> num) -> num -> num) reply answer (R:num -> bool) (W:num -> bool) =
  !(r:num -> num) (h:num -> num) (w:num -> num) v e (m:num -> num) (d:bool) n.
    reply R W r h w v e m ==> answer (credited r) v e w d ==> n < pay r 1000 ==>
    reply R W r h (UPDATE w 1000 n) v e m /\ answer (pay r) v e (UPDATE w 1000 n) d;

define records (pay:(num -> num) -> num -> num) (watch:journal -> (num -> num) -> (num -> num) -> bool) ring ask reply answer R W log s (P:journal -> mach -> bool) =
  !X. (!log s. P log s ==> X log s) ==>
    (!log s t. runs R W s t ==> X log t ==> X log s) ==>
    (!log (r:num -> num) z c p (h:num -> num) nf vf.
      rings ring h p ==> ask R W r h ==> watch log r h ==>
      (?w v e m d. reply R W r h w v e m /\ (!q. ~W q ==> m q = h q) /\ answer (credited r) v e w d) ==>
      (!w v e y d m a b n. reply R W r h w v e m ==> (!q. ~W q ==> m q = h q) ==> answer (credited r) v e w d ==> n < pay r 1000 ==>
        X (Replied log r h v e m) (Mach (UPDATE w 1000 n) y d (p + 4) m a b)) ==>
      X log (Mach r z c p h nf vf)) ==>
    X log s;

define conforms_events pay (visible:(num -> num) -> (num -> num) -> journal -> (num -> num) -> (num -> num) -> bool) ring ask reply answer
    (allowed:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> journal -> mach -> bool) image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> r 30 < WORD ==>
    untouched W p (p + extent image) ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    allowed R W r h ==>
    records pay (visible r h) ring ask reply answer R W NoEvents (Mach r z c p h nf vf) (effect r h);

define conforms_events_data pay (visible:(num -> num) -> (num -> num) -> journal -> (num -> num) -> (num -> num) -> bool) ring ask reply answer
    (allowed:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> journal -> mach -> bool) image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> r 30 < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    allowed R W r h ==>
    records pay (visible r h) ring ask reply answer R W NoEvents (Mach r z c p h nf vf) (effect r h);

define notes (pay:(num -> num) -> num -> num) (watch:journal -> (num -> num) -> (num -> num) -> bool) ask respond answer K f R W log s (P:journal -> mach -> bool) =
  !X. (!log s. P log s ==> X log s) ==>
    (!log s. returns f R W s (X log) ==> X log s) ==>
    (!log (r:num -> num) z c p (h:num -> num) nf vf. K p ==> ask R W r h ==> watch log r h ==>
      (!w v e y d m a b. respond R W r h w v e m ==> (!q. ~W q ==> m q = h q) ==> answer (pay r) v e w d ==>
        X (Replied log r h v e m) (Mach w y d (p + 4) m a b)) ==>
      X log (Mach r z c p h nf vf)) ==>
    X log s;

theorem notes_leave: !pay watch ask respond answer K f R W log s P.
  P log s ==> notes pay watch ask respond answer K f R W log s P
proof
  intro; unfold [notes_def]; intro; apply h2; assumption
qed

theorem notes_lift: !pay watch ask respond answer K f R W log s P.
  returns f R W s (\t. notes pay watch ask respond answer K f R W log t P) ==>
  notes pay watch ask respond answer K f R W log s P
proof
  intro; unfold [notes_def]; intro; apply h3
  apply returns_weaken "f" "R" "W" "s" "\t. notes pay watch ask respond answer K f R W log t P" "X log"
    { intro; unfold_at h5 [notes_def]; apply h5 >> assumption } { assumption }
qed

theorem notes_ring: !pay watch ask respond answer K f R W log r z c p h nf vf P.
  K p ==> ask R W r h ==> watch log r h ==>
  (!k w v e y d m a b. (!i. k i = r i) ==> respond R W k h w v e m ==> (!q. ~W q ==> m q = h q) ==> answer (pay k) v e w d ==>
    notes pay watch ask respond answer K f R W (Replied log k h v e m) (Mach w y d (p + 4) m a b) P) ==>
  notes pay watch ask respond answer K f R W log (Mach r z c p h nf vf) P
proof
  intro; unfold [notes_def]; intro; apply h7 { assumption } { assumption } { assumption }
  intro
  have next "notes pay watch ask respond answer K f R W (Replied log r h v e m) (Mach w y d (p + 4) m a b) P"
    { apply h4 "r" "w" "v" "e" >> { assumption | { intro; simp } } }
  unfold_at next [notes_def]; apply h11 >> assumption
qed

theorem notes_follow: !Q across pay watch ask respond answer K f R W log s P.
  notes pay across ask respond answer K f R W log s Q ==>
  (!trail pending seen. across trail pending seen ==> watch trail pending seen) ==>
  (!later t. Q later t ==> notes pay watch ask respond answer K f R W later t P) ==>
  notes pay watch ask respond answer K f R W log s P
proof
  intro; unfold_at h1 [notes_def]
  apply h1 "\log s. notes pay watch ask respond answer K f R W log s P"
  { assumption }
  { intro; apply notes_lift; assumption }
  { intro; unfold [notes_def]; intro; apply h10 { assumption } { assumption } { apply h2; assumption }
    intro
    have next "notes pay watch ask respond answer K f R W (Replied log' r h v e m) (Mach w y d (p + 4) m a b) P"
      { apply h7 "w" "v" "e" >> assumption }
    unfold_at next [notes_def]; apply h14 >> assumption }
qed

theorem notes_records: !pay watch ring ask respond answer R W lo hi g log s P.
  notes pay watch ask respond answer (places ring g lo hi) (within lo hi (fetch g)) R W log s P ==>
  untouched W lo hi ==> (!q. ~W q ==> memory s q = g q) ==>
  responds ask respond answer R W ==> funded pay respond answer R W ==>
  records pay watch ring ask respond answer R W log s P
proof
  intro; unfold_at h1 [notes_def]; unfold_at h4 [responds_def]; unfold_at h5 [funded_def]
  have all "(!q. ~W q ==> memory s q = g q) ==> records pay watch ring ask respond answer R W log s P"
  { apply h1 "\l s. (!q. ~W q ==> memory s q = g q) ==> records pay watch ring ask respond answer R W l s P"
    { intro; unfold [records_def]; intro; apply h8; assumption }
    { intro; unfold_at h6 [returns_def]
      have there "records pay watch ring ask respond answer R W log' t P"
      { apply h8; intro
        have a "memory t q = memory s' q" { apply reaches_memory "within lo hi (fetch g)" "R" "W" >> assumption }
        rewrite [a]; apply h7; assumption }
      have ran "runs R W s' t"
      { note dyn reaches_runs "within lo hi (fetch g)" "R" "W" "s'" "t"
        apply dyn "g" { assumption } { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
      unfold [records_def]; intro
      unfold_at there [records_def]
      apply h10 "log'" "s'" "t" { assumption } { apply h12 >> assumption } }
    { intro; unfold_at h6 [places_def]; unfold_at h10 [memory_def]
      unfold [records_def]; intro
      apply h15
      { apply rings_kept "W" "lo" "hi" "ring" "g" "h" "p" >> assumption }
      { assumption }
      { assumption }
      { apply h4; assumption }
      intro
      have values "respond R W r h (UPDATE w 1000 n) v e m /\ answer (pay r) v e (UPDATE w 1000 n) d"
      { apply h5 "r" "h" "w" "v" "e" "m" "d" "n" >> assumption }
      cases values
      have next "records pay watch ring ask respond answer R W (Replied log' r h v e m) (Mach (UPDATE w 1000 n) y d (p + 4) m a b) P"
      { apply h9 "(UPDATE w 1000 n)" "v" "e" >> { assumption | { intro; rewrite [memory_def]; have e1 "m q = h q" { apply h17; assumption }; rewrite [e1]; apply h10; assumption } } }
      unfold_at next [records_def]; apply h22 >> assumption } }
  apply all; assumption
qed

theorem implements_events: !n pay visible ring ask respond answer allowed effect image.
  extent image = n ==>
  (!R W. responds ask respond answer R W /\ funded pay respond answer R W) ==>
  (!R W r z c p h nf vf. aligned p ==> loaded image h p ==> p + n < WORD ==> r 30 < WORD ==> allowed R W r h ==>
    notes pay (visible r h) ask respond answer (places ring h p (p + n)) (within p (p + n) (fetch h)) R W NoEvents (Mach r z c p h nf vf) (effect r h)) ==>
  conforms_events pay visible ring ask respond answer allowed effect image
proof
  intro; unfold [conforms_events_def]; rewrite [h1]; intro
  have ready "responds ask respond answer R W /\ funded pay respond answer R W" { apply h2 }
  cases ready
  apply notes_records "pay" "visible r h" "ring" "ask" "respond" "answer" "R" "W" "p" "p + n" "h"
  { apply h3 >> assumption } { assumption } { intro; rewrite [memory_def] } { assumption } { assumption }
qed

theorem implements_events_data: !n pay visible ring ask respond answer allowed effect image.
  extent image = n ==>
  (!R W. responds ask respond answer R W /\ funded pay respond answer R W) ==>
  (!R W r z c p h nf vf. aligned p ==> loaded image h p ==> p + n < WORD ==> r 30 < WORD ==>
    untouched W p (p + n) ==> readable_image R p image ==> allowed R W r h ==>
    notes pay (visible r h) ask respond answer (places ring h p (p + n)) (within p (p + n) (fetch h)) R W NoEvents (Mach r z c p h nf vf) (effect r h)) ==>
  conforms_events_data pay visible ring ask respond answer allowed effect image
proof
  intro; unfold [conforms_events_data_def]; rewrite [h1]; intro
  have ready "responds ask respond answer R W /\ funded pay respond answer R W" { apply h2 }
  cases ready
  apply notes_records "pay" "visible r h" "ring" "ask" "respond" "answer" "R" "W" "p" "p + n" "h"
  { apply h3 >> assumption } { assumption } { intro; rewrite [memory_def] } { assumption } { assumption }
qed
