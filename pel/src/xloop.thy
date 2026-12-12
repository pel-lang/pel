theorem xfunction_trans: !R W s t. xreaches R W s t ==> !u. xreaches R W t u ==> xreaches R W s u
proof
  apply xreaches_induct
  { intro; assumption }
  { intro; apply xreaches_rule2; apply h1; assumption }
qed

define xloop_entry (A:mach -> bool) s = A s;

define xloop_progress (A:mach -> bool) (m:mach -> num) s u = A u /\ m u < m s;

theorem xfunction_loop: !(m:mach -> num) (A:mach -> bool) R W (B:mach -> bool).
  (!t. A t ==> ?u. xreaches R W t u /\ (B u \/ xloop_progress A m t u)) ==>
  !s. xloop_entry A s ==> ?u. xreaches R W s u /\ B u
proof
  unfold [xloop_entry_def, xloop_progress_def]
  intro1; intro1; intro1; intro1; intro1; intro1
  have st "!t. (A:mach -> bool) t ==> ?u. xreaches R W t u /\ ((B:mach -> bool) u \/ A u /\ (m:mach -> num) u < m t)" { assumption }
  apply measure_induct "m"
  intro1; intro1; intro1
  have ih "!y. (m:mach -> num) y < m x ==> (A:mach -> bool) y ==> ?u. xreaches R W y u /\ (B:mach -> bool) u" { assumption }
  obtain "?u. xreaches R W x u /\ ((B:mach -> bool) u \/ (A:mach -> bool) u /\ (m:mach -> num) u < m x)" { apply st; assumption }
  cases "(B:mach -> bool) u"
  { exists "u"; split >> assumption }
  { obtain "?v. xreaches R W u v /\ (B:mach -> bool) v" { apply ih >> { assumption | auto } }
    exists "v"; split
    { apply xfunction_trans "R" "W" "x" "u" >> assumption }
    { assumption } }
qed
