theorem placed_self: !s. placed_on s (memory s) = s
proof apply mach_induct; intro; simp [placed_on_def, memory_def] qed

theorem placed_same: !s u. shed s = shed u ==> placed_on s (memory u) = u
proof intro; use mach_cases "s"; use mach_cases "u"; unfold_at h1 [h2, h3, shed_def, mach_Mach_inj]; rewrite [h2, h3]; simp [placed_on_def, memory_def, mach_Mach_inj]; conjs >> { simp } qed

theorem placed_memory: !s m. memory (placed_on s m) = m
proof apply mach_induct; intro; simp [placed_on_def, memory_def] qed

theorem placed_shed: !s m. shed (placed_on s m) = shed s
proof apply mach_induct; intro; simp [placed_on_def, shed_def] qed

theorem placed_twice: !s m g. placed_on (placed_on s m) g = placed_on s g
proof apply mach_induct; intro; simp [placed_on_def] qed

theorem step_grant: !f s g h R W A B. covers A R ==> covers B W ==> ~(step (placed_on s g) f R W = placed_on s g) ==>
  step (placed_on s h) f A B = step (placed_on s h) f anywhere anywhere
proof
  intro; use mach_cases "s"; unfold_at h3 [h4, placed_on_def, step_def]; rewrite [h4, placed_on_def, step_def]
  apply go_grant "f x3" "R" "W" "g" >> assumption
qed

theorem step_still: !f s g h A B. step (placed_on s g) f A B = placed_on s g ==> step (placed_on s h) f A B = placed_on s h
proof
  intro; use mach_cases "s"; unfold_at h1 [h2, placed_on_def, step_def]; rewrite [h2, placed_on_def, step_def]
  apply go_still "f x3" "g"; assumption
qed

theorem covers_spare: !A q. ~A q ==> covers (spare q) A
proof intro; unfold [covers_def, spare_def]; intro; unfold_at h2 [h3]; absurd qed

theorem asked_read: !f s g R W q. ~(step (placed_on s g) f R W = placed_on s g) ==> asks_read f s q ==> R q
proof
  intro; by_cases "(R:num -> bool) q" >> { assumption |
    { unfold_at h2 [asks_read_def]
      have a "covers (spare q) R" { apply covers_spare; assumption }
      have b "covers anywhere W" { apply covers_all }
      have e "step (placed_on s (memory s)) f (spare q) anywhere = step (placed_on s (memory s)) f anywhere anywhere" { apply step_grant "f" "s" "g" "memory s" "R" "W" >> assumption }
      unfold_at e [placed_self]; absurd } }
qed

theorem asked_write: !f s g R W q. ~(step (placed_on s g) f R W = placed_on s g) ==> asks_write f s q ==> W q
proof
  intro; by_cases "(W:num -> bool) q" >> { assumption |
    { unfold_at h2 [asks_write_def]
      have a "covers (spare q) W" { apply covers_spare; assumption }
      have b "covers anywhere R" { apply covers_all }
      have e "step (placed_on s (memory s)) f anywhere (spare q) = step (placed_on s (memory s)) f anywhere anywhere" { apply step_grant "f" "s" "g" "memory s" "R" "W" >> assumption }
      unfold_at e [placed_self]; absurd } }
qed

theorem step_side: !f s q p. asks_read f s q ==> ~asks_write f s p
proof
  intro; use mach_cases "s"; unfold_at h1 [asks_read_def, h3, step_def]; unfold_at h2 [asks_write_def, h3, step_def]
  note w go_side "f x3"; cases w
  { have e "go (f x3) (spare q) anywhere x0 x1 x2 x3 x4 x5 x6 = go (f x3) anywhere anywhere x0 x1 x2 x3 x4 x5 x6" { apply h4 }; absurd }
  { have e "go (f x3) anywhere (spare p) x0 x1 x2 x3 x4 x5 x6 = go (f x3) anywhere anywhere x0 x1 x2 x3 x4 x5 x6" { apply h4 }; absurd }
qed

theorem step_quiet: !f s h q. ~asks_write f s q ==> memory (step (placed_on s h) f anywhere anywhere) q = h q
proof
  intro; unfold_at h1 [asks_write_def]
  have k "step s f anywhere (spare q) = step s f anywhere anywhere" { by_cases "step s f anywhere (spare q) = step s f anywhere anywhere" >> { assumption | absurd } }
  by_cases "step (placed_on s (memory s)) f anywhere anywhere = placed_on s (memory s)"
  { have e "step (placed_on s h) f anywhere anywhere = placed_on s h" { apply step_still "f" "s" "memory s"; assumption }
    rewrite [e, placed_memory] }
  { have n "~(step (placed_on s (memory s)) f anywhere (spare q) = placed_on s (memory s))" { rewrite [placed_self, k]; unfold_at h2 [placed_self]; assumption }
    have a "covers anywhere anywhere" { apply covers_all }
    have b "covers (spare q) (spare q)" { unfold [covers_def]; intro; assumption }
    have e "step (placed_on s h) f anywhere (spare q) = step (placed_on s h) f anywhere anywhere" { apply step_grant "f" "s" "memory s" "h" "anywhere" "spare q" >> assumption }
    have e2 "step (placed_on s h) f anywhere anywhere = step (placed_on s h) f anywhere (spare q)" { rewrite [e] }
    rewrite [e2]; use mach_cases "s"; rewrite [h3, placed_on_def, step_def]; apply go_memory; unfold [spare_def]; simp }
qed

theorem step_over: !f s g h q. asks_write f s q ==>
  memory (step (placed_on s g) f anywhere anywhere) q = memory (step (placed_on s h) f anywhere anywhere) q
proof
  intro; use mach_cases "s"; unfold_at h1 [asks_write_def, h2, step_def]; rewrite [h2, placed_on_def, step_def]
  apply go_over "f x3" "q" "x4"; assumption
qed

theorem step_enough: !f s h. step (placed_on s h) f (asks_read f s) anywhere = step (placed_on s h) f anywhere anywhere
proof
  intro; use mach_cases "s"; rewrite [h1, placed_on_def, step_def]
  apply go_enough "f x3" "x4"; intro; unfold_at h2 [asks_read_def, step_def]
  by_cases "go (f x3) (spare q) anywhere x0 x1 x2 x3 x4 x5 x6 = go (f x3) anywhere anywhere x0 x1 x2 x3 x4 x5 x6" >> { assumption | absurd }
qed

theorem step_local: !f s g h. (!q. asks_read f s q ==> g q = h q) ==>
  shed (step (placed_on s g) f anywhere anywhere) = shed (step (placed_on s h) f anywhere anywhere)
proof
  intro; have a "step (placed_on s g) f anywhere anywhere = step (placed_on s g) f (asks_read f s) anywhere" { rewrite [step_enough] }
  have b "step (placed_on s h) f anywhere anywhere = step (placed_on s h) f (asks_read f s) anywhere" { rewrite [step_enough] }
  rewrite [a, b]
  use mach_cases "s"; rewrite [h2, placed_on_def, step_def]
  apply go_local; unfold [agree_on_def]; unfold_at h1 [h2]; assumption
qed
