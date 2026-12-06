define played R W (I:trace -> bool) (Q:mach -> trace -> bool) (X:mach -> trace -> bool) s t =
  (?u. runs R W s u /\ (Q u t \/ (at u (\k z c pc h. svc h pc) /\ I t /\ (!s1 t1. tnext u R W t s1 t1 ==> X s1 t1))));

define plays R W (I:trace -> bool) (Q:mach -> trace -> bool) s t =
  (?X. X s t /\ (!a b. X a b ==> played R W I Q X a b));

theorem played_mono: !R W I Q (X:mach -> trace -> bool) (Y:mach -> trace -> bool) s t.
  (!a b. X a b ==> Y a b) ==> played R W I Q X s t ==> played R W I Q Y s t
proof
  intro
  have sub "!a b. (X:mach -> trace -> bool) a b ==> Y a b" { assumption }
  have pl "played R W I Q X s t" { assumption }
  unfold_at pl [played_def]
  have d "Q u t \/ (at u (\k z c pc h. svc h pc) /\ I t /\ (!s1 t1. tnext u R W t s1 t1 ==> (X:mach -> trace -> bool) s1 t1))" { assumption }
  unfold [played_def]; exists "u"; split { assumption }
  { cases d { left; assumption }
    { right; conjs { assumption } { assumption } { intro; apply sub; have nx "!s1 t1. tnext u R W t s1 t1 ==> (X:mach -> trace -> bool) s1 t1" { assumption }; apply nx; assumption } } }
qed

theorem plays_unfold: !R W I Q s t. plays R W I Q s t ==> played R W I Q (plays R W I Q) s t
proof
  intro
  have pl "plays R W I Q s t" { assumption }
  unfold_at pl [plays_def]
  have cl "!a b. (X:mach -> trace -> bool) a b ==> played R W I Q X a b" { assumption }
  apply played_mono "R" "W" "I" "Q" "X" "plays R W I Q" "s" "t"
  { intro; unfold [plays_def]; exists "X"; split >> assumption }
  { apply cl; assumption }
qed

theorem plays_fold: !R W I Q s t. played R W I Q (plays R W I Q) s t ==> plays R W I Q s t
proof
  intro
  unfold [plays_def]; exists "\a b. played R W I Q (plays R W I Q) a b"; split
  { simp []; assumption }
  { intro
    have x "played R W I Q (plays R W I Q) a b" { assumption }
    apply played_mono "R" "W" "I" "Q" "plays R W I Q" "\a b. played R W I Q (plays R W I Q) a b" "a" "b"
    { intro; apply plays_unfold; assumption }
    { assumption } }
qed

theorem plays_done: !R W I (Q:mach -> trace -> bool) s u t. runs R W s u /\ Q u t ==> plays R W I Q s t
proof
  intro; apply plays_fold; unfold [played_def]; exists "u"; split { assumption } { left; assumption }
qed

theorem plays_sys: !R W (I:trace -> bool) (Q:mach -> trace -> bool) s u t.
  runs R W s u /\ at u (\k z c pc h. svc h pc) /\ I t /\ (!s1 t1. tnext u R W t s1 t1 ==> plays R W I Q s1 t1) ==> plays R W I Q s t
proof
  intro; apply plays_fold; unfold [played_def]; exists "u"; split { assumption } { right; conjs >> assumption }
qed

theorem plays_bind: !R W I (Q:mach -> trace -> bool) (Q2:mach -> trace -> bool) s t.
  plays R W I Q s t ==> (!u t1. Q u t1 ==> plays R W I Q2 u t1) ==> plays R W I Q2 s t
proof
  intro
  have next "!u t1. (Q:mach -> trace -> bool) u t1 ==> plays R W I Q2 u t1" { assumption }
  unfold [plays_def]; exists "\a b. plays R W I Q a b \/ plays R W I Q2 a b"; split
  { simp []; left; assumption }
  { intro
    have d "plays R W I Q a b \/ plays R W I Q2 a b" { assumption }
    cases d
    { have p1 "played R W I Q (plays R W I Q) a b" { apply plays_unfold; assumption }
      unfold_at p1 [played_def]
      have ru "runs R W a u" { assumption }
      have e "Q u b \/ (at u (\k z c pc h. svc h pc) /\ I b /\ (!s1 t1. tnext u R W b s1 t1 ==> plays R W I Q s1 t1))" { assumption }
      cases e
      { have p2 "played R W I Q2 (plays R W I Q2) u b" { apply plays_unfold; apply next; assumption }
        unfold_at p2 [played_def]
        have ru2 "runs R W u u'" { assumption }
        have e2 "Q2 u' b \/ (at u' (\k z c pc h. svc h pc) /\ I b /\ (!s1 t1. tnext u' R W b s1 t1 ==> plays R W I Q2 s1 t1))" { assumption }
        unfold [played_def]; exists "u'"; split { apply runs_trans "R" "W" "a" "u" { assumption } { assumption } }
        { cases e2 { left; assumption }
          { right; conjs { assumption } { assumption } { intro; right; have nx "!s1 t1. tnext u' R W b s1 t1 ==> plays R W I Q2 s1 t1" { assumption }; apply nx; assumption } } } }
      { unfold [played_def]; exists "u"; split { assumption }
        { right; conjs { assumption } { assumption } { intro; left; have nx "!s1 t1. tnext u R W b s1 t1 ==> plays R W I Q s1 t1" { assumption }; apply nx; assumption } } } }
    { apply played_mono "R" "W" "I" "Q2" "plays R W I Q2" "\a b. plays R W I Q a b \/ plays R W I Q2 a b" "a" "b"
      { intro; right; assumption }
      { apply plays_unfold; assumption } } }
qed

theorem plays_weak: !R W I (Q:mach -> trace -> bool) (Q2:mach -> trace -> bool) s t.
  plays R W I Q s t ==> (!u t1. Q u t1 ==> Q2 u t1) ==> plays R W I Q2 s t
proof
  intro
  have sub "!u t1. (Q:mach -> trace -> bool) u t1 ==> Q2 u t1" { assumption }
  apply plays_bind "R" "W" "I" "Q" "Q2" "s" "t" { assumption }
  { intro; apply plays_done "R" "W" "I" "Q2" "u" "u" "t1" { apply runs_rule1 } { apply sub; assumption } }
qed

define station R W (I:trace -> bool) u t =
  (at u (\k z c pc h. svc h pc) /\ I t /\ (!s1 t1. tnext u R W t s1 t1 ==> plays R W I (\a b. F) s1 t1));

theorem plays_waits: !R W I s t. plays R W I (\a b. F) s t ==> waits R W (station R W I) s t
proof
  intro
  have p1 "played R W I (\a b. F) (plays R W I (\a b. F)) s t" { apply plays_unfold; assumption }
  unfold_at p1 [played_def]
  have e "F \/ (at u (\k z c pc h. svc h pc) /\ I t /\ (!s1 t1. tnext u R W t s1 t1 ==> plays R W I (\a b. F) s1 t1))" { assumption }
  cases e
  { absurd }
  { unfold [waits_def]; exists "u"; split { assumption } { unfold [station_def]; conjs >> assumption } }
qed

theorem plays_sound: !R W I s t s2 t2. plays R W I (\a b. F) s t ==> treaches R W s t s2 t2 ==> I t2
proof
  intro
  have k "!s t s2 t2. treaches R W s t s2 t2 ==> waits R W (station R W I) s t ==> waits R W (station R W I) s2 t2"
    { apply stations "R" "W" "station R W I"
      { intro; have st "station R W I (Mach r z c p h) t'" { assumption }; unfold_at st [station_def, at_def]; assumption }
      { intro; have st "station R W I s' t'" { assumption }; unfold_at st [station_def]
        have nx "!s1 t1. tnext s' R W t' s1 t1 ==> plays R W I (\a b. F) s1 t1" { assumption }
        apply plays_waits; apply nx; assumption } }
  have last "waits R W (station R W I) s2 t2" { apply k "s" "t" "s2" "t2" { assumption } { apply plays_waits; assumption } }
  unfold_at last [waits_def]
  have st "station R W I u t2" { assumption }
  unfold_at st [station_def]; assumption
qed
