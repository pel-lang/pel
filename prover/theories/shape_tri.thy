define nok (K:num -> bool) (D:num -> bool) (E:num -> bool) (s:mach) (t:elog) (s1:mach) (t1:elog) = F;

define anyk (K:num -> bool) (D:num -> bool) (E:num -> bool) (s:mach) (t:elog) (s1:mach) (t1:elog) = T;

define trg (f:num -> instr) (Rl:(num -> bool) -> (num -> bool) -> (num -> bool) -> mach -> elog -> mach -> elog -> bool) (Gu:(num -> bool) -> (num -> bool) -> (num -> bool) -> mach -> elog -> mach -> elog -> bool)
  (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) =
  !R W s (t:elog) K D E. fines s /\ P s K D E /\ rwperm R W D E ==>
    evr (arm f R W) (Rl K D E) (Gu K D E) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t;

theorem trg_at: !f Rl Gu P Q R W s (t:elog) K D E. trg f Rl Gu P Q ==> fines s ==> P s K D E ==> rwperm R W D E ==>
  evr (arm f R W) (Rl K D E) (Gu K D E) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t
proof
  intro; unfold_at h1 [trg_def]; apply h1; conjs >> assumption
qed

theorem tri_trg: !f P Q. tri f P Q <=> trg f nok anyk P Q
proof
  intro; split
  { intro; unfold [trg_def]; intro
    apply evs_evr_any >> { { simp [nok_def] } | { simp [anyk_def] } | { apply tri_at "f" "P" >> assumption } } }
  { intro; unfold [tri_def]; intro
    apply evr_evs_any "arm f R W" "nok K D E" "anyk K D E"; apply trg_at "f" "nok" "anyk" "P" >> assumption }
qed

theorem trg_frame0: !f P Q G. trg f nok anyk P Q ==> slocal G ==> trg f nok anyk (sstar P G) (sstar Q G)
proof
  intro
  have a "tri f P Q" { rewrite [tri_trg]; assumption }
  have b "tri f (sstar P G) (sstar Q G)" { apply tri_frame >> assumption }
  unfold_at b [tri_trg]; assumption
qed

theorem trg_seq: !f Rl Gu P Q S.
  (!K D E K1 D1 E1 s t s1 t1. inside K1 D1 E1 K D E ==> Rl K D E s t s1 t1 ==> Rl K1 D1 E1 s t s1 t1) ==>
  (!K D E K1 D1 E1 s t s1 t1. inside K1 D1 E1 K D E ==> Gu K1 D1 E1 s t s1 t1 ==> Gu K D E s t s1 t1) ==>
  trg f Rl Gu P Q ==> trg f Rl Gu Q S ==> trg f Rl Gu P S
proof
  intro
  have rl "!K D E K1 D1 E1 s t s1 t1. inside K1 D1 E1 K D E ==> Rl K D E s t s1 t1 ==> Rl K1 D1 E1 s t s1 t1" { assumption }
  have gu "!K D E K1 D1 E1 s t s1 t1. inside K1 D1 E1 K D E ==> Gu K1 D1 E1 s t s1 t1 ==> Gu K D E s t s1 t1" { assumption }
  have b "trg f Rl Gu Q S" { assumption }
  unfold [trg_def]; intro
  apply evr_seq "arm f R W" "Rl K D E" "Gu K D E" "\x. x = t" "\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)"
  { apply trg_at "f" "Rl" "Gu" "P" >> assumption }
  { intro
    have tt "t1 = (t:elog)" { assumption }
    have pm "rwperm R W D1 E1" { apply perm_inside "R" "W" "D" "E" "K1" "D1" "E1" "K" >> assumption }
    have ins "inside K1 D1 E1 K D E" { assumption }
    have kp "keeps K D s s1" { assumption }
    have e "evr (arm f R W) (Rl K1 D1 E1) (Gu K1 D1 E1) (\x. x = t1) (\u x. x = t1 /\ fines u /\ (?K2 D2 E2. S u K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 s1 u)) s1 t1"
      { apply trg_at "f" "Rl" "Gu" "Q" >> assumption }
    unfold_at e [tt]; rewrite [tt]
    apply evr_weak "arm f R W" "Rl K1 D1 E1" "Rl K D E" "Gu K1 D1 E1" "Gu K D E" "\x. x = t" "\x. x = t" "\u x. x = t /\ fines u /\ (?K2 D2 E2. S u K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 s1 u)"
      >> { { intro; apply rl "K" "D" "E" >> assumption } | { intro; apply gu "K" "D" "E" "K1" "D1" "E1" >> assumption } | { intro; assumption } | {
        intro
        conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption
          | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption }
          | { have i2 "inside K1 D1 E1 K D E" { assumption }; unfold_at i2 [inside_def]
              apply keeps_trans "K1" "D1" "K" "D" "s" "s1" >> assumption } } } } } | assumption } }
qed
