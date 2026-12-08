define rgbody (N:'s -> 't -> 's -> 't -> bool) (Rl:'s -> 't -> 's -> 't -> bool) (Gu:'s -> 't -> 's -> 't -> bool) (G:'t -> bool) (P:'s -> 't -> bool) (X:'s -> 't -> bool) (s:'s) (t:'t) =
  !s1 t1. (s1 = s /\ t1 = t \/ Rl s t s1 t1) ==> P s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ X s2 t2));

define evr (N:'s -> 't -> 's -> 't -> bool) (Rl:'s -> 't -> 's -> 't -> bool) (Gu:'s -> 't -> 's -> 't -> bool) (G:'t -> bool) (P:'s -> 't -> bool) (s:'s) (t:'t) =
  !(X:'s -> 't -> bool). (!s t. rgbody N Rl Gu G P X s t ==> X s t) ==> X s t;

theorem rgbody_mono: !N Rl Gu G (P:'s -> 't -> bool) X Y s t. rgbody N Rl Gu G P X s t ==> (!s t. X s t ==> Y s t) ==> rgbody N Rl Gu G P Y s t
proof
  intro; unfold_at h1 [rgbody_def]; unfold [rgbody_def]; intro
  have o "(P:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ X s2 t2))" { apply h1; assumption }
  cases o
  { left; assumption }
  { right; conjs >> { assumption | { intro; have e "Gu s1 t1 s2 t2 /\ (X:'s -> 't -> bool) s2 t2" { apply h6; assumption }; cases e; split { assumption } { apply h2; assumption } } } }
qed

theorem evr_induct: !N Rl Gu G P (X:'s -> 't -> bool). (!s t. rgbody N Rl Gu G P X s t ==> X s t) ==>
  !s t. evr N Rl Gu G P s t ==> X s t
proof
  intro; unfold_at h2 [evr_def]; apply h2; assumption
qed

theorem evr_fold: !N Rl Gu G (P:'s -> 't -> bool) s t. rgbody N Rl Gu G P (evr N Rl Gu G P) s t ==> evr N Rl Gu G P s t
proof
  intro; unfold [evr_def]; intro
  apply h2; apply rgbody_mono "N" "Rl" "Gu" "G" "P" "evr N Rl Gu G P" >> { assumption | { intro; apply evr_induct "N" "Rl" "Gu" "G" "P" "X" >> assumption } }
qed

theorem evr_cases: !N Rl Gu G (P:'s -> 't -> bool) s t. evr N Rl Gu G P s t ==> rgbody N Rl Gu G P (evr N Rl Gu G P) s t
proof
  intro1; intro1; intro1; intro1; intro1
  apply evr_induct
  intro; apply rgbody_mono "N" "Rl" "Gu" "G" "P" "rgbody N Rl Gu G (P:'s -> 't -> bool) (evr N Rl Gu G P)" >> { assumption | { intro; apply evr_fold; assumption } }
qed

define nor (a:num -> num) (h:num -> num) (s:'s) (t:'t) (s1:'s) (t1:'t) = F;

define anyr (a:num -> num) (h:num -> num) (s:'s) (t:'t) (s1:'s) (t1:'t) = T;

theorem nor_eq: !a h (s:'s) (t:'t) s1 t1. (s1 = s /\ t1 = t \/ nor a h s t s1 t1) ==> s1 = s /\ t1 = t
proof
  intro; cases h1 { split >> assumption } { unfold_at h1 [nor_def]; absurd }
qed

theorem evs_evr: !a h N G (P:'s -> 't -> bool) s t. evs N G P s t ==> evr N (nor a h) (anyr a h) G P s t
proof
  intro1; intro1; intro1; intro1; intro1
  apply evs_induct
  { intro; apply evr_fold; unfold [rgbody_def]; intro
    have e "s1 = s /\ t1 = (t:'t)" { apply nor_eq "a" "h"; assumption }
    cases e; left; rewrite [h3, h4]; assumption }
  { intro; apply evr_fold; unfold [rgbody_def]; intro
    have e "s1 = s /\ t1 = (t:'t)" { apply nor_eq "a" "h"; assumption }
    cases e; right; rewrite [h5, h6]; conjs >> { assumption | { intro; split { unfold [anyr_def] } { apply h3; assumption } } } }
qed

theorem evr_evs: !a h N Gu G (P:'s -> 't -> bool) s t. evr N (nor a h) Gu G P s t ==> evs N G P s t
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  apply evr_induct; intro
  have b "rgbody N (nor a h) Gu G (P:'s -> 't -> bool) (evs N G P) s t" { assumption }
  unfold_at b [rgbody_def]
  have o "(P:'s -> 't -> bool) s t \/ (G t /\ canstep N s t /\ (!s2 t2. N s t s2 t2 ==> Gu s t s2 t2 /\ evs N G P s2 t2))" { apply h2; left; split >> simp }
  cases o
  { apply evs_rule1; assumption }
  { apply evs_rule2; conjs >> { assumption | { intro; have e "Gu s t s1 t1 /\ evs N G (P:'s -> 't -> bool) s1 t1" { apply h5; assumption }; cases e; assumption } } }
qed

theorem evr_triv: !a h N G (P:'s -> 't -> bool) s t. evr N (nor a h) (anyr a h) G P s t <=> evs N G P s t
proof
  intro; split { apply evr_evs } { apply evs_evr }
qed

theorem evr_weak: !N Rl Rl1 Gu Gu1 G G1 (P:'s -> 't -> bool) P1.
  (!s t s1 t1. Rl1 s t s1 t1 ==> Rl s t s1 t1) ==> (!s t s1 t1. Gu s t s1 t1 ==> Gu1 s t s1 t1) ==> (!t. G t ==> G1 t) ==> (!s t. P s t ==> P1 s t) ==>
  !s t. evr N Rl Gu G P s t ==> evr N Rl1 Gu1 G1 P1 s t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  apply evr_induct; intro; apply evr_fold
  have b "rgbody N Rl Gu G (P:'s -> 't -> bool) (evr N Rl1 Gu1 G1 P1) s t" { assumption }
  unfold_at b [rgbody_def]; unfold [rgbody_def]; intro
  have o "(P:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ evr N Rl1 Gu1 G1 P1 s2 t2))"
    { apply h6; cases h7 { left; split >> assumption } { right; apply h1; assumption } }
  cases o
  { left; apply h4; assumption }
  { right; conjs >> { { apply h3; assumption } | assumption | { intro; have e "Gu s1 t1 s2 t2 /\ evr N Rl1 Gu1 G1 (P1:'s -> 't -> bool) s2 t2" { apply h10; assumption }; cases e; split { apply h2; assumption } { assumption } } } }
qed

theorem evr_evs_any: !N Rl Gu G (P:'s -> 't -> bool) s t. evr N Rl Gu G P s t ==> evs N G P s t
proof
  intro; apply evr_evs "\i:num. 0" "\i:num. 0" "N" "Gu"
  apply evr_weak "N" "Rl" "nor (\i:num. 0) (\i:num. 0)" "Gu" "Gu" "G" "G" "P" >> { { intro; unfold_at h2 [nor_def]; absurd } | { intro; assumption } | { intro; assumption } | { intro; assumption } | assumption }
qed

theorem evs_evr_any: !N Rl Gu G (P:'s -> 't -> bool) s t. (!s t s1 t1. ~Rl s t s1 t1) ==> (!s t s1 t1. Gu s t s1 t1) ==> evs N G P s t ==> evr N Rl Gu G P s t
proof
  intro
  apply evr_weak "N" "nor (\i:num. 0) (\i:num. 0)" "Rl" "anyr (\i:num. 0) (\i:num. 0)" "Gu" "G" "G" "P" >> { { intro; have x "~(Rl:'s -> 't -> 's -> 't -> bool) s' t' s1 t1" { apply h1 }; absurd } | { intro; apply h2 } | { intro; assumption } | { intro; assumption } | { apply evs_evr; assumption } }
qed

theorem evr_seq: !N Rl Gu G (P:'s -> 't -> bool) Q s t.
  evr N Rl Gu G P s t ==> (!s1 t1. P s1 t1 ==> evr N Rl Gu G Q s1 t1) ==> evr N Rl Gu G Q s t
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t. evr N Rl Gu G (P:'s -> 't -> bool) s t ==> (!s1 t1. P s1 t1 ==> evr N Rl Gu G Q s1 t1) ==> evr N Rl Gu G Q s t"
    { apply evr_induct; intro; apply evr_fold
      have b "rgbody N Rl Gu G (P:'s -> 't -> bool) (\s t. (!s1 t1. P s1 t1 ==> evr N Rl Gu G Q s1 t1) ==> evr N Rl Gu G Q s t) s t" { assumption }
      have pq "!s1 t1. (P:'s -> 't -> bool) s1 t1 ==> evr N Rl Gu G Q s1 t1" { assumption }
      unfold_at b [rgbody_def]; unfold [rgbody_def]; intro
      have o "(P:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ ((!s1 t1. P s1 t1 ==> evr N Rl Gu G Q s1 t1) ==> evr N Rl Gu G Q s2 t2)))" { apply h3; assumption }
      cases o
      { have q "evr N Rl Gu G (Q:'s -> 't -> bool) s1 t1" { apply pq; assumption }
        have c "!s2 t2. (s2 = s1 /\ t2 = t1 \/ Rl s1 t1 s2 t2) ==> (Q:'s -> 't -> bool) s2 t2 \/ (G t2 /\ canstep N s2 t2 /\ (!s3 t3. N s2 t2 s3 t3 ==> Gu s2 t2 s3 t3 /\ evr N Rl Gu G Q s3 t3))"
          { have c0 "rgbody N Rl Gu G (Q:'s -> 't -> bool) (evr N Rl Gu G Q) s1 t1" { apply evr_cases; assumption }; unfold_at c0 [rgbody_def]; assumption }
        apply c; left; split >> simp }
      { right; conjs >> { assumption | { intro; have e "Gu s1 t1 s2 t2 /\ ((!s1 t1. (P:'s -> 't -> bool) s1 t1 ==> evr N Rl Gu G Q s1 t1) ==> evr N Rl Gu G Q s2 t2)" { apply h7; assumption }; cases e; split { assumption } { apply h10; assumption } } } } }
  intro; apply all >> assumption
qed

theorem evr_rely: !N Rl Gu G (P:'s -> 't -> bool) s t s1 t1. (!s t s1 t1 s2 t2. Rl s t s1 t1 ==> Rl s1 t1 s2 t2 ==> Rl s t s2 t2) ==>
  evr N Rl Gu G P s t ==> Rl s t s1 t1 ==> evr N Rl Gu G P s1 t1
proof
  intro
  have c "rgbody N Rl Gu G (P:'s -> 't -> bool) (evr N Rl Gu G P) s t" { apply evr_cases; assumption }
  apply evr_fold; unfold_at c [rgbody_def]; unfold [rgbody_def]; intro
  apply h4; right; cases h5
  { rewrite [h5, h6]; assumption }
  { apply h1 "s" "t" "s1" "t1" >> assumption }
qed

theorem evr_noloop: !N Rl Gu G (P:'s -> 't -> bool) s t. evr N Rl Gu G P s t ==> P s t \/ ~N s t s t
proof
  intro1; intro1; intro1; intro1; intro1
  apply evr_induct; intro
  have b "rgbody N Rl Gu G (P:'s -> 't -> bool) (\s t. P s t \/ ~N s t s t) s t" { assumption }
  unfold_at b [rgbody_def]
  have o "(P:'s -> 't -> bool) s t \/ (G t /\ canstep N s t /\ (!s2 t2. N s t s2 t2 ==> Gu s t s2 t2 /\ (P s2 t2 \/ ~N s2 t2 s2 t2)))" { apply h2; left; split >> simp }
  cases o
  { left; assumption }
  { cases "N s t s t"
    { have e "Gu s t s t /\ ((P:'s -> 't -> bool) s t \/ ~N s t s t)" { apply h5; assumption }
      cases e; cases h8 { left; assumption } { right; assumption } }
    { right; assumption } }
qed

define rsbody (N:'s -> 't -> 's -> 't -> bool) (Rl:'s -> 't -> 's -> 't -> bool) (Gu:'s -> 't -> 's -> 't -> bool) (G:'t -> bool) (P:'s -> 't -> bool) (X:'s -> 't -> bool) (s:'s) (t:'t) =
  !s1 t1. (s1 = s /\ t1 = t \/ Rl s t s1 t1) ==> P s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ ~N s1 t1 s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ X s2 t2));

define rsr (N:'s -> 't -> 's -> 't -> bool) (Rl:'s -> 't -> 's -> 't -> bool) (Gu:'s -> 't -> 's -> 't -> bool) (G:'t -> bool) (P:'s -> 't -> bool) (s:'s) (t:'t) =
  ?(I:'s -> 't -> bool). I s t /\ (!s t. I s t ==> rsbody N Rl Gu G P I s t);

theorem rsbody_mono: !N Rl Gu G (P:'s -> 't -> bool) X Y s t. rsbody N Rl Gu G P X s t ==> (!s t. X s t ==> Y s t) ==> rsbody N Rl Gu G P Y s t
proof
  intro; unfold_at h1 [rsbody_def]; unfold [rsbody_def]; intro
  have o "(P:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ ~N s1 t1 s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ X s2 t2))" { apply h1; assumption }
  cases o
  { left; assumption }
  { right; conjs >> { assumption | { intro; have e "Gu s1 t1 s2 t2 /\ (X:'s -> 't -> bool) s2 t2" { apply h7; assumption }; cases e; split { assumption } { apply h2; assumption } } } }
qed

theorem rsr_intro: !N Rl Gu G (P:'s -> 't -> bool) I s t. I s t ==> (!s t. I s t ==> rsbody N Rl Gu G P I s t) ==> rsr N Rl Gu G P s t
proof
  intro; unfold [rsr_def]; exists "I"; split >> assumption
qed

theorem rsr_cases: !N Rl Gu G (P:'s -> 't -> bool) s t. rsr N Rl Gu G P s t ==> rsbody N Rl Gu G P (rsr N Rl Gu G P) s t
proof
  intro; unfold_at h1 [rsr_def]
  apply rsbody_mono "N" "Rl" "Gu" "G" "P" "I" >> { { apply h2; assumption } | { intro; apply rsr_intro "N" "Rl" "Gu" "G" "P" "I" >> assumption } }
qed

theorem evr_rsr: !N Rl Gu G (P:'s -> 't -> bool) s t. evr N Rl Gu G P s t ==> rsr N Rl Gu G P s t
proof
  intro; apply rsr_intro "N" "Rl" "Gu" "G" "P" "evr N Rl Gu G P" >> { assumption | {
    intro
    have c "!s1 t1. (s1 = s' /\ t1 = t' \/ Rl s' t' s1 t1) ==> (P:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ evr N Rl Gu G P s2 t2))"
      { have c0 "rgbody N Rl Gu G (P:'s -> 't -> bool) (evr N Rl Gu G P) s' t'" { apply evr_cases; assumption }; unfold_at c0 [rgbody_def]; assumption }
    unfold [rsbody_def]; intro
    have o "(P:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ evr N Rl Gu G P s2 t2))" { apply c; assumption }
    cases o
    { left; assumption }
    { cases "(P:'s -> 't -> bool) s1 t1"
      { left; assumption }
      { right; conjs >> { assumption | {
          intro
          have e "Gu s1 t1 s1 t1 /\ evr N Rl Gu G (P:'s -> 't -> bool) s1 t1" { apply h6; assumption }
          have nl "(P:'s -> 't -> bool) s1 t1 \/ ~N s1 t1 s1 t1" { apply evr_noloop "N" "Rl" "Gu" "G"; cases e; assumption }
          cases nl { absurd } { absurd } } | assumption } } } } }
qed

theorem rsr_seq: !N Rl Gu G (P:'s -> 't -> bool) Q s t.
  rsr N Rl Gu G P s t ==> (!s1 t1. P s1 t1 ==> rsr N Rl Gu G Q s1 t1) ==> rsr N Rl Gu G Q s t
proof
  intro
  have pq "!s1 t1. (P:'s -> 't -> bool) s1 t1 ==> rsr N Rl Gu G Q s1 t1" { assumption }
  apply rsr_intro "N" "Rl" "Gu" "G" "Q" "\s t. rsr N Rl Gu G (P:'s -> 't -> bool) s t \/ rsr N Rl Gu G Q s t" >> { { simp []; left; assumption } | {
    intro1; intro1; intro1
    cases h3
    { have c "!s1 t1. (s1 = s' /\ t1 = t' \/ Rl s' t' s1 t1) ==> (P:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ ~N s1 t1 s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ rsr N Rl Gu G P s2 t2))"
        { have c0 "rsbody N Rl Gu G (P:'s -> 't -> bool) (rsr N Rl Gu G P) s' t'" { apply rsr_cases; assumption }; unfold_at c0 [rsbody_def]; assumption }
      unfold [rsbody_def]; intro
      have o "(P:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ ~N s1 t1 s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ rsr N Rl Gu G P s2 t2))" { apply c; assumption }
      cases o
      { have d "!s2 t2. (s2 = s1 /\ t2 = t1 \/ Rl s1 t1 s2 t2) ==> (Q:'s -> 't -> bool) s2 t2 \/ (G t2 /\ canstep N s2 t2 /\ ~N s2 t2 s2 t2 /\ (!s3 t3. N s2 t2 s3 t3 ==> Gu s2 t2 s3 t3 /\ rsr N Rl Gu G Q s3 t3))"
          { have d0 "rsbody N Rl Gu G (Q:'s -> 't -> bool) (rsr N Rl Gu G Q) s1 t1" { apply rsr_cases; apply pq; assumption }; unfold_at d0 [rsbody_def]; assumption }
        have o2 "(Q:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ ~N s1 t1 s1 t1 /\ (!s3 t3. N s1 t1 s3 t3 ==> Gu s1 t1 s3 t3 /\ rsr N Rl Gu G Q s3 t3))" { apply d; left; split >> simp }
        cases o2
        { left; assumption }
        { right; conjs >> { assumption | { intro; have e "Gu s1 t1 s2 t2 /\ rsr N Rl Gu G (Q:'s -> 't -> bool) s2 t2" { apply h9; assumption }; cases e; split { assumption } { simp []; right; assumption } } } } }
      { right; conjs >> { assumption | { intro; have e "Gu s1 t1 s2 t2 /\ rsr N Rl Gu G (P:'s -> 't -> bool) s2 t2" { apply h8; assumption }; cases e; split { assumption } { simp []; left; assumption } } } } }
    { apply rsbody_mono "N" "Rl" "Gu" "G" "Q" "rsr N Rl Gu G Q" >> { { apply rsr_cases; assumption } | { intro; simp []; right; assumption } } } } }
qed

theorem evr_rsr_seq: !N Rl Gu G (P:'s -> 't -> bool) Q s t.
  evr N Rl Gu G P s t ==> (!s1 t1. P s1 t1 ==> rsr N Rl Gu G Q s1 t1) ==> rsr N Rl Gu G Q s t
proof
  intro; apply rsr_seq "N" "Rl" "Gu" "G" "P" >> { { apply evr_rsr; assumption } | assumption }
qed

define nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) (t0:'t) s1 t1 = (P s1 t1 \/ (~(t1 = t0) /\ I s1 t1));

define evlive (N:'s -> 't -> 's -> 't -> bool) (Rl:'s -> 't -> 's -> 't -> bool) (Gu:'s -> 't -> 's -> 't -> bool) (G:'t -> bool) (P:'s -> 't -> bool) (s:'s) (t:'t) =
  ?(I:'s -> 't -> bool). I s t /\ (!s t. I s t ==> evr N Rl Gu G (nxt P I t) s t);

theorem evr_evlive: !N Rl Gu G (P:'s -> 't -> bool) s t. evr N Rl Gu G P s t ==> evlive N Rl Gu G P s t
proof
  intro; unfold [evlive_def]; exists "evr N Rl Gu G (P:'s -> 't -> bool)"; split
  { assumption }
  { intro; apply evr_weak "N" "Rl" "Rl" "Gu" "Gu" "G" "G" "P" >> { { intro; assumption } | { intro; assumption } | { intro; assumption } | { intro; unfold [nxt_def]; left; assumption } | assumption } }
qed

theorem evlive_rsr: !N Rl Gu G (P:'s -> 't -> bool) s t. evlive N Rl Gu G P s t ==> rsr N Rl Gu G P s t
proof
  intro; unfold_at h1 [evlive_def]
  have ii "!s t. (I:'s -> 't -> bool) s t ==> evr N Rl Gu G (nxt (P:'s -> 't -> bool) I t) s t" { assumption }
  have body "!s' t'. (?t0. evr N Rl Gu G (nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0) s' t') ==> rsbody N Rl Gu G P (\s t. ?t0. evr N Rl Gu G (nxt P I t0) s t) s' t'" {
    intro1; intro1; intro1
    have c "!s1 t1. (s1 = s' /\ t1 = t' \/ Rl s' t' s1 t1) ==> nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0 s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ evr N Rl Gu G (nxt P I t0) s2 t2))"
      { have c0 "rgbody N Rl Gu G (nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0) (evr N Rl Gu G (nxt P I t0)) s' t'" { apply evr_cases; assumption }; unfold_at c0 [rgbody_def]; assumption }
    unfold [rsbody_def]; intro1; intro1; intro1
    have o "nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0 s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ evr N Rl Gu G (nxt P I t0) s2 t2))" { apply c; assumption }
    cases "(P:'s -> 't -> bool) s1 t1"
    { left; assumption }
    { right
      cases "~(t1 = t0) /\ (I:'s -> 't -> bool) s1 t1"
      { have e1 "evr N Rl Gu G (nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t1) s1 t1" { apply ii; assumption }
        have d "nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t1 s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ evr N Rl Gu G (nxt P I t1) s2 t2))"
          { have d0 "rgbody N Rl Gu G (nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t1) (evr N Rl Gu G (nxt P I t1)) s1 t1" { apply evr_cases; assumption }; unfold_at d0 [rgbody_def]; apply h8; left; split >> simp }
        have nn "~nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t1 s1 t1" { unfold [nxt_def]; simp []; assumption }
        have nl "nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t1 s1 t1 \/ ~N s1 t1 s1 t1" { apply evr_noloop "N" "Rl" "Gu" "G"; assumption }
        cases d
        { absurd }
        { conjs >> { assumption | { cases nl { absurd } { assumption } } | { intro; have z "Gu s1 t1 s2 t2 /\ evr N Rl Gu G (nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t1) s2 t2" { apply h10; assumption }; cases z; split { assumption } { exists "t1"; assumption } } } } }
      { have nn "~nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0 s1 t1" { unfold [nxt_def]; intro; cases h7 { absurd } { have x "~(t1 = t0) /\ (I:'s -> 't -> bool) s1 t1" { split >> assumption }; absurd } }
        cases o
        { absurd }
        { conjs >> { assumption | {
            intro
            have z "Gu s1 t1 s1 t1 /\ evr N Rl Gu G (nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0) s1 t1" { apply h9; assumption }
            have nl "nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0 s1 t1 \/ ~N s1 t1 s1 t1" { apply evr_noloop "N" "Rl" "Gu" "G"; cases z; assumption }
            cases nl { absurd } { absurd } }
          | { intro; have z "Gu s1 t1 s2 t2 /\ evr N Rl Gu G (nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0) s2 t2" { apply h9; assumption }; cases z; split { assumption } { exists "t0"; assumption } } } } } } }
  apply rsr_intro "N" "Rl" "Gu" "G" "P" "\s t. ?t0. evr N Rl Gu G (nxt (P:'s -> 't -> bool) (I:'s -> 't -> bool) t0) s t"
  { exists "t"; apply ii; assumption }
  { intro; apply body; exists "t0"; assumption }
qed

define meets3 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C (n:num)
  (M:(num -> num) -> num -> bool) (A:(num -> num) -> (num -> num) -> 't -> 't -> bool)
  (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> 't -> (num -> (num -> num) -> 't -> bool) -> bool) (q:num)
  (E:('s -> 't -> 's -> 't -> bool) -> ('s -> 't -> 's -> 't -> bool) -> ('s -> 't -> 's -> 't -> bool) -> ('t -> bool) -> ('s -> 't -> bool) -> 's -> 't -> bool)
  (Rl:(num -> num) -> (num -> num) -> 's -> 't -> 's -> 't -> bool) (Gu:(num -> num) -> (num -> num) -> 's -> 't -> 's -> 't -> bool) =
  !R W s t Q. c_enter C s q /\ c_room C R W s n /\
    Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
    E (N R W) (Rl (c_args C s) (c_mem C s)) (Gu (c_args C s) (c_mem C s)) (A (c_args C s) (c_mem C s) t)
      (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\
        (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t;

theorem meets2_meets3: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q <=> meets3 N C n M A Z q evr nor anyr
proof
  intro; unfold [meets2_def, meets3_def, evr_triv]
qed

theorem meets3_mode: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q E E1 Rl Gu.
  meets3 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q E Rl Gu ==>
  (!N0 Rl0 Gu0 G P s t. E N0 Rl0 Gu0 G P s t ==> E1 N0 Rl0 Gu0 G P s t) ==> meets3 N C n M A Z q E1 Rl Gu
proof
  intro; unfold_at h1 [meets3_def]; unfold [meets3_def]; intro; apply h2; apply h1; conjs >> assumption
qed

theorem meets3_reactive: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q Rl Gu.
  meets3 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q evr Rl Gu ==> meets3 N C n M A Z q rsr Rl Gu
proof
  intro; apply meets3_mode "N" "C" "n" "M" "A" "Z" "q" "evr:('s -> 't -> 's -> 't -> bool) -> ('s -> 't -> 's -> 't -> bool) -> ('s -> 't -> 's -> 't -> bool) -> ('t -> bool) -> ('s -> 't -> bool) -> 's -> 't -> bool" >> { assumption | { intro; apply evr_rsr; assumption } }
qed

theorem meets3_progress: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q Rl Gu.
  meets3 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q evr Rl Gu ==> meets3 N C n M A Z q evlive Rl Gu
proof
  intro; apply meets3_mode "N" "C" "n" "M" "A" "Z" "q" "evr:('s -> 't -> 's -> 't -> bool) -> ('s -> 't -> 's -> 't -> bool) -> ('s -> 't -> 's -> 't -> bool) -> ('t -> bool) -> ('s -> 't -> bool) -> 's -> 't -> bool" >> { assumption | { intro; apply evr_evlive; assumption } }
qed

theorem meets3_safe: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q Rl Gu.
  meets3 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q evlive Rl Gu ==> meets3 N C n M A Z q rsr Rl Gu
proof
  intro; apply meets3_mode "N" "C" "n" "M" "A" "Z" "q" "evlive:('s -> 't -> 's -> 't -> bool) -> ('s -> 't -> 's -> 't -> bool) -> ('s -> 't -> 's -> 't -> bool) -> ('t -> bool) -> ('s -> 't -> bool) -> 's -> 't -> bool" >> { assumption | { intro; apply evlive_rsr; assumption } }
qed

theorem meets2_reactive: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==> meets3 N C n M A Z q rsr nor anyr
proof
  intro; apply meets3_reactive; have e "meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q" { assumption }; unfold_at e [meets2_meets3]; assumption
qed

theorem meets3_at: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q E Rl Gu R W (s:'s) t Q.
  meets3 N C n M A Z q E Rl Gu ==> c_enter C s q ==> c_room C R W s n ==>
  Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
  E (N R W) (Rl (c_args C s) (c_mem C s)) (Gu (c_args C s) (c_mem C s)) (A (c_args C s) (c_mem C s) t)
    (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t
proof
  intro; unfold_at h1 [meets3_def]; apply h1; conjs >> assumption
qed

theorem post3_weak: !C (s:'s) n M M1 (Q:num -> (num -> num) -> 't -> bool) u t1. (!a p. M a p ==> M1 a p) ==>
  c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p) ==>
  c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M1 (c_args C s) p ==> c_mem C u p = c_mem C s p)
proof
  intro; conjs >> { assumption | { intro; apply h4 >> { assumption | { intro; apply h6; apply h1; assumption } } } }
qed

theorem meets3_weak: !N C n M M1 (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) A1 Z Z1 q Rl Rl1 Gu Gu1.
  meets3 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q evr Rl Gu ==>
  (!a p. M a p ==> M1 a p) ==> (!a h t x. A a h t x ==> A1 a h t x) ==> (!U V a h t Q. Z1 U V a h t Q ==> Z U V a h t Q) ==>
  (!a h s t s1 t1. Rl1 a h s t s1 t1 ==> Rl a h s t s1 t1) ==> (!a h s t s1 t1. Gu a h s t s1 t1 ==> Gu1 a h s t s1 t1) ==>
  meets3 N C n M1 A1 Z1 q evr Rl1 Gu1
proof
  intro; unfold [meets3_def]; intro
  apply evr_weak "N R W" "Rl (c_args C s) (c_mem C s)" "Rl1 (c_args C s) (c_mem C s)" "Gu (c_args C s) (c_mem C s)" "Gu1 (c_args C s) (c_mem C s)" "A (c_args C s) (c_mem C s) t" "A1 (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)"
    >> { { intro; apply h5; assumption } | { intro; apply h6; assumption } | { intro; apply h3; assumption }
       | { intro; apply post3_weak "C" "s" "n" "M" >> assumption }
       | { apply meets3_at "N" "C" "n" "M" "A" "Z" "q" "evr" "Rl" "Gu" >> { assumption | { apply h4; assumption } } } }
qed

theorem meets3_call: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q Rl Gu R W Rl0 Gu0 G (P:'s -> 't -> bool) K s t.
  meets3 N C n M A Z q evr Rl Gu ==>
  evr (N R W) Rl0 Gu0 G (\s1 t1. c_enter C s1 q /\ c_room C R W s1 n /\ Z (\p. R p /\ ~c_own C s1 n p) (\p. W p /\ ~c_own C s1 n p) (c_args C s1) (c_mem C s1) t1 (K s1 t1) /\ (!t2. A (c_args C s1) (c_mem C s1) t1 t2 ==> G t2) /\ (!x y x1 y1. Rl0 x y x1 y1 ==> Rl (c_args C s1) (c_mem C s1) x y x1 y1) /\ (!x y x1 y1. Gu (c_args C s1) (c_mem C s1) x y x1 y1 ==> Gu0 x y x1 y1) /\ (!u t2. c_leave C s1 u /\ K s1 t1 (c_result C u) (c_mem C u) t2 /\ (!p. ~c_own C s1 n p /\ ~M (c_args C s1) p ==> c_mem C u p = c_mem C s1 p) ==> evr (N R W) Rl0 Gu0 G P u t2)) s t ==>
  evr (N R W) Rl0 Gu0 G P s t
proof
  intro; apply evr_seq "N R W" "Rl0" "Gu0" "G" "\s1 t1. c_enter C s1 q /\ c_room C R W s1 n /\ Z (\p. R p /\ ~c_own C s1 n p) (\p. W p /\ ~c_own C s1 n p) (c_args C s1) (c_mem C s1) t1 (K s1 t1) /\ (!t2. A (c_args C s1) (c_mem C s1) t1 t2 ==> G t2) /\ (!x y x1 y1. Rl0 x y x1 y1 ==> Rl (c_args C s1) (c_mem C s1) x y x1 y1) /\ (!x y x1 y1. Gu (c_args C s1) (c_mem C s1) x y x1 y1 ==> Gu0 x y x1 y1) /\ (!u t2. c_leave C s1 u /\ K s1 t1 (c_result C u) (c_mem C u) t2 /\ (!p. ~c_own C s1 n p /\ ~M (c_args C s1) p ==> c_mem C u p = c_mem C s1 p) ==> evr (N R W) Rl0 Gu0 G P u t2)" >> { assumption | {
    intro
    apply evr_seq "N R W" "Rl0" "Gu0" "G" "\u t2. c_leave C s1 u /\ K s1 t1 (c_result C u) (c_mem C u) t2 /\ (!p. ~c_own C s1 n p /\ ~M (c_args C s1) p ==> c_mem C u p = c_mem C s1 p)"
    { apply evr_weak "N R W" "Rl (c_args C s1) (c_mem C s1)" "Rl0" "Gu (c_args C s1) (c_mem C s1)" "Gu0" "A (c_args C s1) (c_mem C s1) t1" "G" "\u t2. c_leave C s1 u /\ K s1 t1 (c_result C u) (c_mem C u) t2 /\ (!p. ~c_own C s1 n p /\ ~M (c_args C s1) p ==> c_mem C u p = c_mem C s1 p)"
        >> { { intro; apply h7; assumption } | { intro; apply h8; assumption } | { intro; apply h6; assumption } | { intro; conjs >> assumption }
           | { apply meets3_at "N" "C" "n" "M" "A" "Z" "q" "evr" "Rl" "Gu" >> assumption } } }
    { intro; apply h9; conjs >> assumption } } }
qed

theorem rtrans0: !(Rl:'s -> 't -> 's -> 't -> bool) s t s1 t1 s2 t2. (!s t s1 t1 s2 t2. Rl s t s1 t1 ==> Rl s1 t1 s2 t2 ==> Rl s t s2 t2) ==>
  (s1 = s /\ t1 = t \/ Rl s t s1 t1) ==> Rl s1 t1 s2 t2 ==> Rl s t s2 t2
proof
  intro; cases h2 { simp_at h3 [h2, h4]; assumption } { apply h1 "s" "t" "s1" "t1" >> assumption }
qed

theorem evr_rely0: !N Rl Gu G (P:'s -> 't -> bool) s t s1 t1. (!s t s1 t1 s2 t2. Rl s t s1 t1 ==> Rl s1 t1 s2 t2 ==> Rl s t s2 t2) ==>
  evr N Rl Gu G P s t ==> (s1 = s /\ t1 = t \/ Rl s t s1 t1) ==> evr N Rl Gu G P s1 t1
proof
  intro; cases h3 { rewrite [h3, h4]; assumption } { apply evr_rely "N" "Rl" "Gu" "G" "P" "s" "t" >> assumption }
qed

theorem rgbody_rely: !N Rl Gu G (P:'s -> 't -> bool) X s t s1 t1. (!s t s1 t1 s2 t2. Rl s t s1 t1 ==> Rl s1 t1 s2 t2 ==> Rl s t s2 t2) ==>
  rgbody N Rl Gu G P X s t ==> Rl s t s1 t1 ==> rgbody N Rl Gu G P X s1 t1
proof
  intro; unfold_at h2 [rgbody_def]; unfold [rgbody_def]; intro
  apply h2; right; cases h4 { rewrite [h4, h5]; assumption } { apply h1 "s" "t" "s1" "t1" >> assumption }
qed

theorem rgbody_at: !N Rl Gu G (P:'s -> 't -> bool) X s t s1 t1. rgbody N Rl Gu G P X s t ==> (s1 = s /\ t1 = t \/ Rl s t s1 t1) ==>
  P s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> Gu s1 t1 s2 t2 /\ X s2 t2))
proof
  intro; unfold_at h1 [rgbody_def]; apply h1; assumption
qed

define par (N1:'s -> 't -> 's -> 't -> bool) (P1:'s -> 't -> bool) N2 (P2:'s -> 't -> bool) s t s1 t1 =
  ((~P1 s t /\ N1 s t s1 t1) \/ (~P2 s t /\ N2 s t s1 t1));

theorem par_rule: !N1 N2 R1 R2 G1 G2 R G (P1:'s -> 't -> bool) P2.
  (!s t s1 t1 s2 t2. R1 s t s1 t1 ==> R1 s1 t1 s2 t2 ==> R1 s t s2 t2) ==> (!s t s1 t1 s2 t2. R2 s t s1 t1 ==> R2 s1 t1 s2 t2 ==> R2 s t s2 t2) ==>
  (!s t s1 t1. G1 s t s1 t1 ==> R2 s t s1 t1) ==> (!s t s1 t1. G2 s t s1 t1 ==> R1 s t s1 t1) ==>
  (!s t s1 t1. R s t s1 t1 ==> R1 s t s1 t1 /\ R2 s t s1 t1) ==>
  !s t. evr N1 R1 G1 G P1 s t ==> evr N2 R2 G2 G P2 s t ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro1; intro1; intro1; intro1; intro1
  have r1 "!s t s1 t1 s2 t2. (R1:'s -> 't -> 's -> 't -> bool) s t s1 t1 ==> (R1:'s -> 't -> 's -> 't -> bool) s1 t1 s2 t2 ==> (R1:'s -> 't -> 's -> 't -> bool) s t s2 t2" { assumption }
  have r2 "!s t s1 t1 s2 t2. (R2:'s -> 't -> 's -> 't -> bool) s t s1 t1 ==> (R2:'s -> 't -> 's -> 't -> bool) s1 t1 s2 t2 ==> (R2:'s -> 't -> 's -> 't -> bool) s t s2 t2" { assumption }
  have g12 "!s t s1 t1. G1 s t s1 t1 ==> (R2:'s -> 't -> 's -> 't -> bool) s t s1 t1" { assumption }
  have g21 "!s t s1 t1. G2 s t s1 t1 ==> (R1:'s -> 't -> 's -> 't -> bool) s t s1 t1" { assumption }
  have rr "!s t s1 t1. R s t s1 t1 ==> (R1:'s -> 't -> 's -> 't -> bool) s t s1 t1 /\ R2 s t s1 t1" { assumption }
  have inner "!s t. evr N2 R2 G2 G (P2:'s -> 't -> bool) s t ==> evr N2 R2 G2 G (P2:'s -> 't -> bool) s t /\ (rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s t ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s t)"
    { apply evr_induct; intro1; intro1; intro1
      have b2 "rgbody N2 R2 G2 G (P2:'s -> 't -> bool) (\c d. evr N2 R2 G2 G P2 c d /\ (rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d)) s t" { assumption }
      have e2 "evr N2 R2 G2 G (P2:'s -> 't -> bool) s t" { apply evr_fold; apply rgbody_mono "N2" "R2" "G2" "G" "P2" "(\c d. evr N2 R2 G2 G P2 c d /\ (rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d))" >> { assumption | { intro; assumption } } }
      split { assumption } {
        intro1
        have c1 "rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s t" { assumption }
        apply evr_fold; unfold [rgbody_def]; intro1; intro1; intro1
        have hr "s1 = s /\ t1 = t \/ R s t s1 t1" { assumption }
        have q1 "s1 = s /\ t1 = t \/ R1 s t s1 t1" { cases hr { left; split >> assumption } { right; have x "R1 s t s1 t1 /\ R2 s t s1 t1" { apply rr; assumption }; cases x; assumption } }
        have q2 "s1 = s /\ t1 = t \/ R2 s t s1 t1" { cases hr { left; split >> assumption } { right; have x "R1 s t s1 t1 /\ R2 s t s1 t1" { apply rr; assumption }; cases x; assumption } }
        have o1 "P1 s1 t1 \/ (G t1 /\ canstep N1 s1 t1 /\ (!s2 t2. N1 s1 t1 s2 t2 ==> G1 s1 t1 s2 t2 /\ (evr N2 R2 G2 G (P2:'s -> 't -> bool) s2 t2 ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s2 t2)))" { apply rgbody_at "N1" "R1" "G1" "G" "P1" "(\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d)" "s" "t" >> assumption }
        have o2 "(P2:'s -> 't -> bool) s1 t1 \/ (G t1 /\ canstep N2 s1 t1 /\ (!s2 t2. N2 s1 t1 s2 t2 ==> G2 s1 t1 s2 t2 /\ (evr N2 R2 G2 G (P2:'s -> 't -> bool) s2 t2 /\ (rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s2 t2 ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s2 t2))))" { apply rgbody_at "N2" "R2" "G2" "G" "P2" "(\c d. evr N2 R2 G2 G P2 c d /\ (rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d))" "s" "t" >> assumption }
        have es1 "evr N2 R2 G2 G (P2:'s -> 't -> bool) s1 t1" { apply evr_rely0 "N2" "R2" "G2" "G" "P2" "s" "t" >> assumption }
        have ga "~P1 s1 t1 ==> G t1" { intro1; cases o1 { absurd } { assumption } }
        have gb "~(P2:'s -> 't -> bool) s1 t1 ==> G t1" { intro1; cases o2 { absurd } { assumption } }
        have ca "~P1 s1 t1 ==> canstep N1 s1 t1" { intro1; cases o1 { absurd } { assumption } }
        have cb "~(P2:'s -> 't -> bool) s1 t1 ==> canstep N2 s1 t1" { intro1; cases o2 { absurd } { assumption } }
        have na "~P1 s1 t1 ==> (!s2 t2. N1 s1 t1 s2 t2 ==> G1 s1 t1 s2 t2 /\ (evr N2 R2 G2 G (P2:'s -> 't -> bool) s2 t2 ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s2 t2))" { intro1; cases o1 { absurd } { assumption } }
        have nb "~(P2:'s -> 't -> bool) s1 t1 ==> (!s2 t2. N2 s1 t1 s2 t2 ==> G2 s1 t1 s2 t2 /\ (evr N2 R2 G2 G (P2:'s -> 't -> bool) s2 t2 /\ (rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s2 t2 ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s2 t2)))" { intro1; cases o2 { absurd } { assumption } }
        cases "P1 s1 t1 /\ (P2:'s -> 't -> bool) s1 t1"
        { left; split >> assumption }
        { right
          have one "~P1 s1 t1 \/ ~(P2:'s -> 't -> bool) s1 t1" { cases "P1 s1 t1" { right; intro; have x "P1 s1 t1 /\ (P2:'s -> 't -> bool) s1 t1" { split >> assumption }; absurd } { left; assumption } }
          conjs
          { cases one { apply ga; assumption } { apply gb; assumption } }
          { unfold [canstep_def, par_def]
            cases one
            { obtain "?x y. N1 s1 t1 x y" { have cs "canstep N1 s1 t1" { apply ca; assumption }; unfold_at cs [canstep_def]; exists "s1'" "t1'"; assumption }
              exists "x" "y"; left; split >> assumption }
            { obtain "?x y. N2 s1 t1 x y" { have cs "canstep N2 s1 t1" { apply cb; assumption }; unfold_at cs [canstep_def]; exists "s1'" "t1'"; assumption }
              exists "x" "y"; right; split >> assumption } }
          { intro1; intro1; intro1
            have hp "(~P1 s1 t1 /\ N1 s1 t1 s2 t2) \/ (~(P2:'s -> 't -> bool) s1 t1 /\ N2 s1 t1 s2 t2)" { have hp0 "par N1 P1 N2 (P2:'s -> 't -> bool) s1 t1 s2 t2" { assumption }; unfold_at hp0 [par_def]; assumption }
            cases hp
            { have z "G1 s1 t1 s2 t2 /\ (evr N2 R2 G2 G (P2:'s -> 't -> bool) s2 t2 ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s2 t2)" { apply na >> assumption }
              have z1 "G1 s1 t1 s2 t2" { cases z; assumption }
              have z2 "evr N2 R2 G2 G (P2:'s -> 't -> bool) s2 t2 ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s2 t2" { cases z; assumption }
              simp []; { apply z2; apply evr_rely "N2" "R2" "G2" "G" "P2" "s1" "t1" >> { assumption | { apply g12; assumption } } } }
            { have z "G2 s1 t1 s2 t2 /\ (evr N2 R2 G2 G (P2:'s -> 't -> bool) s2 t2 /\ (rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s2 t2 ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s2 t2))" { apply nb >> assumption }
              have z1 "G2 s1 t1 s2 t2" { cases z; assumption }
              have z2 "rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s2 t2 ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s2 t2" { cases z; assumption }
              simp []; { apply z2; apply rgbody_rely "N1" "R1" "G1" "G" "P1" "(\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d)" "s" "t" >> { assumption | { apply rtrans0 "R1" "s" "t" "s1" "t1" >> { assumption | { apply g21; assumption } } } } } } } } } }
  apply evr_induct; intro1; intro1; intro1; intro1
  have b1 "rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s t" { assumption }
  have x2 "rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s t ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s t" { have x "evr N2 R2 G2 G (P2:'s -> 't -> bool) s t /\ (rgbody N1 R1 G1 G P1 (\c d. evr N2 R2 G2 G P2 c d ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) c d) s t ==> evr (par N1 P1 N2 P2) R (\x y x1 y1. G1 x y x1 y1 \/ G2 x y x1 y1) G (\x y. P1 x y /\ P2 x y) s t)" { apply inner; assumption }; cases x; assumption }
  apply x2; assumption
qed

datatype gs = Gs num num (num -> num);

primrec gp1: (!a b (h:num -> num). gp1 (Gs a b h) = a);

primrec gp2: (!a b (h:num -> num). gp2 (Gs a b h) = b);

primrec gmem: (!a b (h:num -> num). gmem (Gs a b h) = h);

define inc1 (s:gs) (t:'t) (s1:gs) (t1:'t) = (gp1 s = 0 /\ s1 = Gs 1 (gp2 s) (UPDATE (gmem s) 0 (gmem s 0 + 1)) /\ t1 = t);

define inc2 (s:gs) (t:'t) (s1:gs) (t1:'t) = (gp2 s = 0 /\ s1 = Gs (gp1 s) 1 (UPDATE (gmem s) 0 (gmem s 0 + 1)) /\ t1 = t);

define cnt c s = (gmem s 0 = c + gp1 s + gp2 s);

define done1 c (s:gs) (t:'t) = (gp1 s = 1 /\ cnt c s);

define done2 c (s:gs) (t:'t) = (gp2 s = 1 /\ cnt c s);

define keep1 c (s:gs) (t:'t) (s1:gs) (t1:'t) = (gp1 s1 = gp1 s /\ t1 = t /\ (cnt c s ==> cnt c s1));

define keep2 c (s:gs) (t:'t) (s1:gs) (t1:'t) = (gp2 s1 = gp2 s /\ t1 = t /\ (cnt c s ==> cnt c s1));

theorem keep1_trans: !c s (t:'t) s1 t1 s2 t2. keep1 c s t s1 t1 ==> keep1 c s1 t1 s2 t2 ==> keep1 c s t s2 t2
proof
  intro; unfold_at h1 [keep1_def]; unfold_at h2 [keep1_def]; unfold [keep1_def]; conjs
  { simp [h1, h2] } { simp [h3, h5] } { intro; apply h6; apply h4; assumption }
qed

theorem keep2_trans: !c s (t:'t) s1 t1 s2 t2. keep2 c s t s1 t1 ==> keep2 c s1 t1 s2 t2 ==> keep2 c s t s2 t2
proof
  intro; unfold_at h1 [keep2_def]; unfold_at h2 [keep2_def]; unfold [keep2_def]; conjs
  { simp [h1, h2] } { simp [h3, h5] } { intro; apply h6; apply h4; assumption }
qed

theorem thread1_end: !c G s (t:'t). gp1 s = 1 /\ cnt c s ==> evr inc1 (keep1 c) (keep2 c) G (done1 c) s t
proof
  intro; apply evr_fold; unfold [rgbody_def]; intro; left; unfold [done1_def]
  cases h3
  { rewrite [h3]; split >> assumption }
  { unfold_at h3 [keep1_def]; split { simp [h3, h1] } { apply h5; assumption } }
qed

theorem thread1: !c s (t:'t). gp1 s = 0 /\ cnt c s ==> evr inc1 (keep1 c) (keep2 c) (\x. T) (done1 c) s t
proof
  intro; apply evr_fold; unfold [rgbody_def]; intro
  have a "gp1 s1 = 0 /\ cnt c s1" { cases h3 { rewrite [h3]; split >> assumption } { unfold_at h3 [keep1_def]; split { simp [h3, h1] } { apply h5; assumption } } }
  right; conjs
  { simp }
  { unfold [canstep_def, inc1_def]; exists "Gs 1 (gp2 s1) (UPDATE (gmem s1) 0 (gmem s1 0 + 1))" "t1"; cases a; conjs >> simp }
  { intro; unfold_at h4 [inc1_def]; cases a
    have c2 "cnt c s2" { unfold [cnt_def]; unfold_at h7 [cnt_def]; rewrite [h5]; simp [gp1_def, gp2_def, gmem_def, update_at]; arith }
    split
    { unfold [keep2_def]; conjs { rewrite [h5]; simp [gp2_def] } { assumption } { intro; assumption } }
    { apply thread1_end >> { assumption | { rewrite [h5]; simp [gp1_def] } } } }
qed

theorem thread2_end: !c G s (t:'t). gp2 s = 1 /\ cnt c s ==> evr inc2 (keep2 c) (keep1 c) G (done2 c) s t
proof
  intro; apply evr_fold; unfold [rgbody_def]; intro; left; unfold [done2_def]
  cases h3
  { rewrite [h3]; split >> assumption }
  { unfold_at h3 [keep2_def]; split { simp [h3, h1] } { apply h5; assumption } }
qed

theorem thread2: !c s (t:'t). gp2 s = 0 /\ cnt c s ==> evr inc2 (keep2 c) (keep1 c) (\x. T) (done2 c) s t
proof
  intro; apply evr_fold; unfold [rgbody_def]; intro
  have a "gp2 s1 = 0 /\ cnt c s1" { cases h3 { rewrite [h3]; split >> assumption } { unfold_at h3 [keep2_def]; split { simp [h3, h1] } { apply h5; assumption } } }
  right; conjs
  { simp }
  { unfold [canstep_def, inc2_def]; exists "Gs (gp1 s1) 1 (UPDATE (gmem s1) 0 (gmem s1 0 + 1))" "t1"; cases a; conjs >> simp }
  { intro; unfold_at h4 [inc2_def]; cases a
    have c2 "cnt c s2" { unfold [cnt_def]; unfold_at h7 [cnt_def]; rewrite [h5]; simp [gp1_def, gp2_def, gmem_def, update_at]; arith }
    split
    { unfold [keep1_def]; conjs { rewrite [h5]; simp [gp1_def] } { assumption } { intro; assumption } }
    { apply thread2_end >> { assumption | { rewrite [h5]; simp [gp2_def] } } } }
qed

theorem two_incr: !c s (t:'t). gp1 s = 0 /\ gp2 s = 0 /\ gmem s 0 = c ==>
  evs (par inc1 (done1 c) inc2 (done2 c)) (\x. T) (\u x. gmem u 0 = c + 2) s t
proof
  intro
  have i "cnt c s" { unfold [cnt_def]; simp [h1, h2, h3] }
  have e "evr (par inc1 (done1 c) inc2 (done2 c)) (nor (\i. 0) (\i. 0)) (\x y x1 y1. keep2 c x y x1 y1 \/ keep1 c x y x1 y1) (\x:'t. T) (\x y. done1 c x y /\ done2 c x y) s t"
    { apply par_rule "inc1" "inc2" "keep1 c" "keep2 c" "keep2 c" "keep1 c" >> {
        { use keep1_trans "c"; assumption }
      | { use keep2_trans "c"; assumption }
      | { intro; assumption }
      | { intro; unfold_at h4 [nor_def]; absurd }
      | { apply thread1 >> assumption }
      | { apply thread2 >> assumption } } }
  have v "evs (par inc1 (done1 c) inc2 (done2 c)) (\x:'t. T) (\x y. done1 c x y /\ done2 c x y) s t" { apply evr_evs "\i. 0" "\i. 0" "par inc1 (done1 c) inc2 (done2 c)" "\x y x1 y1. keep2 c x (y:'t) x1 y1 \/ keep1 c x y x1 y1"; assumption }
  apply evs_weak "par inc1 (done1 c) inc2 (done2 c)" "\x:'t. T" "\x:'t. T" "\x y. done1 c x (y:'t) /\ done2 c x y" >> { { intro; simp } | { intro; unfold_at h4 [done1_def, cnt_def]; unfold_at h5 [done2_def, cnt_def]; cases h4; cases h5; arith } | assumption }
qed

define wobs (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) (O:'s -> 'o -> 'o) R W s (x:'t # 'o) s1 (x1:'t # 'o) =
  (N R W s (FST x) s1 (FST x1) /\ SND x1 = O s (SND x));

define liftA (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) a h (x:'t # 'o) (y:'t # 'o) = A a h (FST x) (FST y);

define liftZ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> 't -> (num -> (num -> num) -> 't -> bool) -> bool) U V a h (x:'t # 'o) (Q:num -> (num -> num) -> 't # 'o -> bool) =
  Z U V a h (FST x) (\v h1 t1. !y. FST y = t1 ==> Q v h1 y);

theorem liftA_eta: !(A:(num -> num) -> (num -> num) -> 't -> 't -> bool) a h (x:'t # 'o). liftA A a h x = (\y. A a h (FST x) (FST y))
proof
  intro; ext; unfold [liftA_def]
qed

theorem evs_wobs: !N (O:'s -> 'o -> 'o) R W G (P:'s -> 't -> bool) s t. evs (N R W) G P s t ==>
  !x. FST x = t ==> evs (wobs N O R W) (\y. G (FST y)) (\u y. P u (FST y)) s x
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  apply evs_induct
  { intro; apply evs_rule1; simp []; rewrite [h2]; assumption }
  { intro
    have e "FST (x:'t # 'o) = t" { assumption }
    apply evs_rule2
    { rewrite [e]; assumption }
    { obtain "?s1 t1. (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W s t s1 t1" { have c "canstep ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) s t" { assumption }; unfold_at c [canstep_def]; exists "s1" "t1"; assumption }
      unfold [canstep_def, wobs_def]; exists "s1" "(t1, (O:'s -> 'o -> 'o) s (SND (x:'t # 'o)))"; simp [e]; assumption }
    { intro
      have w "(N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W s t s1 (FST (t1:'t # 'o))" { have w0 "wobs N (O:'s -> 'o -> 'o) R W s x s1 t1" { assumption }; unfold_at w0 [wobs_def]; have w1 "(N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W s (FST (x:'t # 'o)) s1 (FST (t1:'t # 'o))" { assumption }; simp_at w1 [e]; assumption }
      have nx "!y. FST y = FST (t1:'t # 'o) ==> evs (wobs N (O:'s -> 'o -> 'o) R W) (\y. G (FST y)) (\u y. (P:'s -> 't -> bool) u (FST y)) s1 y" { apply h3; assumption }
      apply nx; simp } }
qed

theorem meets2_wobs: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q (O:'s -> 'o -> 'o).
  meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==> meets2 (wobs N O) C n M (liftA A) (liftZ Z) q
proof
  intro; unfold [meets2_def]; intro
  have z "Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) (FST (t:'t # 'o)) (\v h1 t1. !y. FST y = t1 ==> (Q:num -> (num -> num) -> 't # 'o -> bool) v h1 y)"
    { have z0 "liftZ Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) (t:'t # 'o) (Q:num -> (num -> num) -> 't # 'o -> bool)" { assumption }; unfold_at z0 [liftZ_def]; assumption }
  have e "evs ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) (FST (t:'t # 'o))) (\u t1. c_leave C s u /\ (!y. FST y = t1 ==> (Q:num -> (num -> num) -> 't # 'o -> bool) (c_result C u) (c_mem C u) y) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s (FST t)"
    { use meets2_at "N" "C" "n" "M" "A" "Z" "q" "R" "W" "s" "FST (t:'t # 'o)" "\v h1 t1. !y. FST y = t1 ==> (Q:num -> (num -> num) -> 't # 'o -> bool) v h1 y"; assumption }
  have f "evs (wobs N (O:'s -> 'o -> 'o) R W) (\y. (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) (FST (t:'t # 'o)) (FST y)) (\u y. c_leave C s u /\ (!y1. FST y1 = FST y ==> (Q:num -> (num -> num) -> 't # 'o -> bool) (c_result C u) (c_mem C u) y1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply evs_wobs "N" "O" "R" "W" "A (c_args C s) (c_mem C s) (FST (t:'t # 'o))" "\u t1. c_leave C s u /\ (!y. FST y = t1 ==> (Q:num -> (num -> num) -> 't # 'o -> bool) (c_result C u) (c_mem C u) y) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" "s" "FST (t:'t # 'o)" >> { assumption | simp } }
  rewrite [liftA_eta]
  have w "!s1 x1. evs (wobs N (O:'s -> 'o -> 'o) R W) (\y. (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) (FST (t:'t # 'o)) (FST y)) (\u y. c_leave C s u /\ (!y1. FST y1 = FST y ==> (Q:num -> (num -> num) -> 't # 'o -> bool) (c_result C u) (c_mem C u) y1) /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s1 x1 ==> evs (wobs N O R W) (\y. (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) (FST (t:'t # 'o)) (FST y)) (\u t1. c_leave C s u /\ (Q:num -> (num -> num) -> 't # 'o -> bool) (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s1 x1"
    { apply evs_weak >> { { intro; assumption } | { intro; simp_at h5 []; conjs >> { assumption | { apply h6; simp } } } } }
  apply w; assumption
qed

theorem ct_post: !(L:'p -> 'o) (Pub:(num -> num) -> (num -> num) -> 'p) Q a1 h1 a2 h2 v1 m1 (t1:'t) (o1:'o) v2 m2 t2 o2.
  (!a h v m t o. Q a h v m (t, o) ==> o = L (Pub a h)) ==> Pub a1 h1 = Pub a2 h2 ==>
  Q a1 h1 v1 m1 (t1, o1) ==> Q a2 h2 v2 m2 (t2, o2) ==> o1 = o2
proof
  intro
  have e1 "o1 = (L:'p -> 'o) (Pub a1 h1)" { apply h1 "a1" "h1" "v1" "m1" "t1"; assumption }
  have e2 "o2 = (L:'p -> 'o) (Pub a2 h2)" { apply h1 "a2" "h2" "v2" "m2" "t2"; assumption }
  rewrite [e1, e2, h2]
qed
