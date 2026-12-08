datatype instr2 = Old instr | Nop2;

primrec go2:
  (!i R W (r:num -> num) z c p (h:num -> num) nf vf. go2 (Old i) R W r z c p h nf vf = go i R W r z c p h nf vf) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf. go2 Nop2 R W r z c p h nf vf = Mach r z c (WADD p 4) h nf vf);

primrec step2: (!r z c p h (f:num -> instr2) R W nf vf. step2 (Mach r z c p h nf vf) f R W = go2 (f p) R W r z c p h nf vf);

define arm2 (f:num -> instr2) (R:num -> bool) (W:num -> bool) (s:mach) (t:'t) (s1:mach) (t1:'t) = (s1 = step2 s f R W /\ t1 = t);

theorem step2_old: !f R W s. step2 s (\p. Old (f p)) R W = step s f R W
proof
  intro; use mach_cases "s"; rewrite [h1, step2_def, step_def, go2_def]
qed

theorem arm2_old: !f. arm2 (\p. Old (f p)) = (arm f:(num -> bool) -> (num -> bool) -> mach -> 't -> mach -> 't -> bool)
proof
  intro; ext; ext; ext; ext; ext; ext; unfold [arm2_def, arm_def, step2_old]
qed

theorem grow_in: !f C B n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2_in (arm f) C B n M A Z q ==> meets2_in (arm2 (\p. Old (f p))) C B n M A Z q
proof
  intro; rewrite [arm2_old]; assumption
qed

theorem grow_any: !f C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2_any (arm f) C n M A Z q ==> meets2_any (arm2 (\p. Old (f p))) C n M A Z q
proof
  intro; rewrite [arm2_old]; assumption
qed

theorem grow: !f C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2 (arm f) C n M A Z q ==> meets2 (arm2 (\p. Old (f p))) C n M A Z q
proof
  intro; rewrite [arm2_old]; assumption
qed
