theorem shed_memory: !s q. memory (shed s) q = 0
proof apply mach_induct; intro; simp [shed_def, memory_def] qed

theorem shed_flat: !s. (!q. memory s q = 0) ==> shed s = s
proof
  apply mach_induct; intro; unfold_at h1 [memory_def]
  have z "x4 = (\q. 0)" { ext; rewrite [h1] }
  rewrite [shed_def, z]
qed

theorem bare_step: !f h i M n a b. plain f h i M n a b ==> ~(step (shed (core a)) f nothing nothing = shed (core a)) ==>
  shed (core b) = step (shed (core a)) f nothing nothing /\ (!q. seen b q = seen a q) /\ owed b = owed a /\ rises a b
proof
  intro; unfold_at h1 [plain_def]
  have e "placed_on (core a) (memory (shed (core a))) = shed (core a)" { apply placed_same; rewrite [shed_twice] }
  have go2 "~(step (placed_on (core a) (memory (shed (core a)))) f nothing nothing = placed_on (core a) (memory (shed (core a))))" { rewrite [e]; assumption }
  have noR "!q. ~asks_read f (core a) q" { intro; have no "nothing q" { apply asked_read "f" "core a" "memory (shed (core a))" "nothing" "nothing" >> assumption }; unfold_at no [nothing_def]; absurd }
  have noW "!q. ~asks_write f (core a) q" { intro; have no "nothing q" { apply asked_write "f" "core a" "memory (shed (core a))" "nothing" "nothing" >> assumption }; unfold_at no [nothing_def]; absurd }
  have c "covers nothing nothing" { apply covers_same }
  have same "step (placed_on (core a) (memory (shed (core a)))) f nothing nothing = step (placed_on (core a) (memory (shed (core a)))) f anywhere anywhere" { apply step_grant "f" "core a" "memory (shed (core a))" "memory (shed (core a))" "nothing" "nothing" >> assumption }
  have loc "shed (step (placed_on (core a) (sight M h at)) f anywhere anywhere) = shed (step (placed_on (core a) (memory (shed (core a)))) f anywhere anywhere)" { apply step_local; intro; have no "~asks_read f (core a) q" { apply noR }; absurd }
  have flat "shed (step (shed (core a)) f nothing nothing) = step (shed (core a)) f nothing nothing"
  { apply shed_flat; intro
    have r "reaches f nothing nothing (shed (core a)) (step (shed (core a)) f nothing nothing)" { apply reaches_rule2; apply reaches_rule1 }
    have m "memory (step (shed (core a)) f nothing nothing) q = memory (shed (core a)) q" { apply reaches_outside "f" "nothing" "nothing" { assumption } { unfold [nothing_def]; simp } }
    rewrite [m, shed_memory] }
  have same2 "step (shed (core a)) f nothing nothing = step (placed_on (core a) (memory (shed (core a)))) f anywhere anywhere" { unfold_at same [e]; rewrite [e]; assumption }
  conjs
  { rewrite [h1, shed_twice, loc]; unfold_at flat [same2]; rewrite [same2]; assumption }
  { intro; apply h5 { apply noR } { apply noW } }
  { rewrite [h7]; ext; simp [noW] }
  { assumption }
qed

theorem shed_bank: !s. bank (shed s) = bank s
proof apply mach_induct; intro; simp [shed_def, bank_def] qed

theorem shed_count: !s. counter (shed s) = counter s
proof apply mach_induct; intro; simp [shed_def, counter_def] qed

theorem below_none: !a q. ~below 0 a q
proof intro; unfold_at h1 [below_def]; arith qed

theorem bare_call: !keeps back M a b. call keeps back 0 M a b ==>
  called keeps back 0 (shed (core a)) (shed (core b)) /\ (!q. seen b q = seen a q) /\ owed b = owed a /\ rises a b
proof
  intro; unfold_at h1 [call_def]
  have same "!q. seen b q = seen a q" { intro; note w h4 "q"; cases w { assumption } { have no "~below 0 (bank (core a) 31) q" { apply below_none }; absurd } }
  conjs
  { unfold [called_def]; rewrite [shed_bank, shed_bank, shed_count, shed_count]; conjs { assumption } { assumption } { intro; rewrite [shed_memory, shed_memory] } { intro; left; rewrite [shed_memory, shed_memory] } }
  { assumption }
  { rewrite [h6]; ext; simp [same] }
  { assumption }
qed

theorem shed_gain: !s t v. shed (gain s t v) = gain (shed s) t v
proof apply mach_induct; intro; rewrite [gain_def, shed_def, shed_def, gain_def] qed

theorem shed_pass: !s. shed (pass s) = pass (shed s)
proof apply mach_induct; intro; rewrite [pass_def, shed_def, shed_def, pass_def] qed

theorem gain_memory: !s t v. memory (gain s t v) = memory s
proof apply mach_induct; intro; rewrite [gain_def, memory_def, memory_def] qed

theorem pass_memory: !s. memory (pass s) = memory s
proof apply mach_induct; intro; rewrite [pass_def, memory_def, memory_def] qed

theorem reaches_next: !f R W s t. reaches f R W s t ==> reaches f R W s (step t f R W)
proof
  intro; have g "!u. reaches f R W t u ==> reaches f R W s u" { intro; apply reaches_trans "f" "R" "W" "s" "t" >> assumption }
  apply g; apply reaches_rule2; apply reaches_rule1
qed
