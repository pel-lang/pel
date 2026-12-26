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

define off_stack (R:num -> bool) lo hi x = (R x /\ ~(lo <= x /\ x < (hi:num)));

theorem same_place: !U s t. same_on U s t ==> place_of s = place_of t
proof intro; unfold_at h1 [same_on_def]; have a "s = Mach r z c p h nf vf" { assumption }; have b "t = Mach r z c p g nf vf" { assumption }; rewrite [a, b, place_of_def] qed

theorem covered_each: !regs inputs effects laws room image. (!p. covered_at p regs inputs effects laws room image) ==> covered regs inputs effects laws room image
proof intro; unfold_at h1 [covered_at_def]; unfold [covered_def]; intro; apply h1 "p" "R" "W" "r" "z" "c" "h" "nf" "vf" "lo" "g" "k" >> assumption qed

theorem covered_here: !p regs inputs effects laws room image. covered regs inputs effects laws room image ==> covered_at p regs inputs effects laws room image
proof intro; unfold_at h1 [covered_def]; unfold [covered_at_def]; intro; apply h1 "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo" "g" "k" >> assumption qed
