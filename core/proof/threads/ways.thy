theorem over_mach: !(p:num -> mach) i a b. UPDATE (UPDATE p i a) i b = UPDATE p i b
proof intro; ext; unfold [UPDATE_def]; by_cases "x = i" { simp [h1] } { simp [h1] } qed

theorem gone: !x v. x < WORD ==> v < WORD ==> (WSUB x v = 0 <=> x = v) /\ WSUB x v < WORD
proof
  intro; unfold_at h1 [WORD_def]; unfold_at h2 [WORD_def]; unfold [WSUB_def, WORD_def]; diffs; split
  { split { intro; arith } { intro; arith } } { arith }
qed

theorem run_loop: !f r p d q s x v m R W. f p = Sub 4 4 2 ==> WADD p 4 = d ==> f d = Ext (Cbr 1 1 4 18446744073709551608) ==> WADD d 4 = q ==> WADD d 18446744073709551608 = s ==>
  r 2 = v ==> r 4 = x ==> x < WORD ==> v < WORD ==> reaches f R W (regs r p m) (regs (UPDATE r 4 (WSUB x v)) (if x = v then q else s) m)
proof
  intro; have l2 "(WSUB x v = 0 <=> x = v) /\ WSUB x v < WORD" { apply gone >> assumption }; cases l2
  have z "WSUB x v = 0 <=> x = v" { assumption }; have lt "WSUB x v < WORD" { assumption }
  have s1 "step (regs r p m) f R W = regs (UPDATE r 4 (WSUB x v)) d m" { unfold [regs_def]; rewrite [step_def, h1, go_def, h2, h6, h7] }
  have s2 "step (regs (UPDATE r 4 (WSUB x v)) d m) f R W = regs (UPDATE r 4 (WSUB x v)) (if x = v then q else s) m"
  { unfold [regs_def]; have r4 "aget 1 (UPDATE r 4 (WSUB x v)) 4 = WSUB x v" { unfold [aget_def, alim_def]; simp [update_at]; apply word_same; assumption }
    rewrite [step_def, h3, go_def, ago_def, r4, h4, h5, z]; by_cases "x = v" { simp [h12] } { simp [h12] } }
  apply go_next "f" "R" "W" "regs r p m" "regs (UPDATE r 4 (WSUB x v)) d m" { assumption }
  apply go_next "f" "R" "W" "regs (UPDATE r 4 (WSUB x v)) d m" "regs (UPDATE r 4 (WSUB x v)) (if x = v then q else s) m" { assumption }
  apply reaches_rule1
qed

theorem run_ret: !f r p q m R W. f p = Ret ==> r 30 = q ==> step (regs r p m) f R W = regs r q m
proof intro; unfold [regs_def]; rewrite [step_def, h1, go_def, h2] qed

theorem ways_quiet: !f act h c p m i r k s l. i < c ==> p i = regs r k zero ==> act k = Quiet ==>
  (!g R W. step (regs r k g) f R W = regs s l g) ==> way f act h c (UPDATE p i (regs s l zero)) m ==> way f act h c p m
proof
  intro; note k0 regs_parts "r" "k" "zero"; cases k0
  have pe "p i = regs r k zero" { assumption }; have ce "counter (regs r k zero) = k" { assumption }; have st "!g R W. step (regs r k g) f R W = regs s l g" { assumption }
  apply way_quiet "f" "act" "h" "c" "p" "m" "i" "regs s l zero" { assumption } { rewrite [pe, ce]; assumption } { rewrite [pe]; apply never_asks "f" "regs r k zero" "regs s l zero"; intro; apply st }
  { rewrite [pe, regs_on, st, regs_shed] } { assumption }
qed

theorem ways_load: !f act h c p m i r k l t n b P v. i < c ==> p i = regs r k zero ==> act k = Quiet ==> f k = Ldrb t n b ==> WADD k 4 = l ==> WADD (r n) (r b) = P ==> m P = v ==>
  way f act h c (UPDATE p i (regs (UPDATE r t v) l zero)) m ==> way f act h c p m
proof
  intro; note k0 regs_parts "r" "k" "zero"; cases k0
  have pe "p i = regs r k zero" { assumption }; have ce "counter (regs r k zero) = k" { assumption }; have mv "m P = v" { assumption }
  have st "!g R W. R P ==> step (regs r k g) f R W = regs (UPDATE r t (g P)) l g" { intro; apply run_ldrb "f" "r" "k" "l" "t" "n" "b" "P" >> assumption }
  have any "anywhere P" { rewrite [anywhere_all] }
  apply way_quiet "f" "act" "h" "c" "p" "m" "i" "regs (UPDATE r t v) l zero" { assumption } { rewrite [pe, ce]; assumption }
  { rewrite [pe]; intro; have aw "asks_write f (regs r k zero) q" { assumption }; unfold_at aw [asks_write_def]
    have e1 "step (regs r k zero) f anywhere (spare q) = regs (UPDATE r t (zero P)) l zero" { apply st; assumption }
    have e2 "step (regs r k zero) f anywhere anywhere = regs (UPDATE r t (zero P)) l zero" { apply st; assumption }
    have e "step (regs r k zero) f anywhere (spare q) = step (regs r k zero) f anywhere anywhere" { rewrite [e1, e2] }; absurd }
  { have e2 "step (regs r k m) f anywhere anywhere = regs (UPDATE r t (m P)) l m" { apply st; assumption }; rewrite [pe, regs_on, e2, regs_shed, mv] } { assumption }
qed

theorem regs_differ: !r p m s q g. ~(p = q) ==> ~(regs r p m = regs s q g)
proof
  intro; have z "counter (regs r p m) = counter (regs s q g)" { rewrite [h2] }
  note k1 regs_parts "r" "p" "m"; note k2 regs_parts "s" "q" "g"; cases k1; cases k2
  have c1 "counter (regs r p m) = p" { assumption }; have c2 "counter (regs s q g) = q" { assumption }; unfold_at z [c1, c2]; absurd
qed

theorem ways_store: !f act h c p m i r k l t n b P v. i < c ==> p i = regs r k zero ==> act k = Quiet ==> f k = Strb t n b ==> WADD k 4 = l ==> ~(k = l) ==> WADD (r n) (r b) = P ==> MOD (r t) 256 = v ==>
  way f act h c (UPDATE p i (regs r l zero)) (UPDATE m P v) ==> way f act h c p m
proof
  intro; note k0 regs_parts "r" "k" "zero"; cases k0
  have pe "p i = regs r k zero" { assumption }; have ce "counter (regs r k zero) = k" { assumption }; have tv "MOD (r t) 256 = v" { assumption }
  have st "!g R W. W P ==> step (regs r k g) f R W = regs r l (UPDATE g P (MOD (r t) 256))" { intro; apply run_strb "f" "r" "k" "l" "t" "n" "b" "P" >> assumption }
  have any "anywhere P" { rewrite [anywhere_all] }
  have all "!g. step (regs r k g) f anywhere anywhere = regs r l (UPDATE g P v)" { intro; have e "step (regs r k g) f anywhere anywhere = regs r l (UPDATE g P (MOD (r t) 256))" { apply st; assumption }; rewrite [e, tv] }
  apply way_store "f" "act" "h" "c" "p" "m" "i" "P" "v" "regs r l zero" { assumption } { rewrite [pe, ce]; assumption }
  { intro; rewrite [pe]; unfold [asks_write_def]; rewrite [all]
    by_cases "q = P"
    { have e "q = P" { assumption }
      have off "step (regs r k zero) f anywhere (spare q) = regs r k zero"
      { have fk "f k = Strb t n b" { assumption }; have wa "WADD (r n) (r b) = P" { assumption }; have s "spare P P <=> F" { unfold [spare_def]; simp }
        rewrite [e]; unfold [regs_def]; rewrite [step_def, fk, go_def, wa]; simp [s] }
      have ne "~(regs r k zero = regs r l (UPDATE zero P v))" { apply regs_differ; assumption }
      rewrite [off]; split { intro; assumption } { intro; absurd } }
    { have e "~(q = P)" { assumption }
      have off "step (regs r k zero) f anywhere (spare q) = regs r l (UPDATE zero P v)"
      { have e2 "step (regs r k zero) f anywhere (spare q) = regs r l (UPDATE zero P (MOD (r t) 256))" { apply st; unfold [spare_def]; intro; have e3 "q = P" { arith }; absurd }; rewrite [e2, tv] }
      rewrite [off]; simp [e] } }
  { intro; rewrite [pe, regs_on, all]; note k2 regs_parts "r" "l" "UPDATE g P v"; cases k2; have mm "memory (regs r l (UPDATE g P v)) = UPDATE g P v" { assumption }; rewrite [mm, update_at] }
  { intro; rewrite [pe, regs_on, all, regs_shed] }
  assumption
qed

theorem ways_tell: !f act h c p m i r k l s P v. i < c ==> p i = regs r k zero ==> act k = Last 8 T 2 s ==> r s = P ==> r 2 = v ==> v < WORD ==> cell_ok 8 P ==> WADD k 4 = l ==>
  way f act h c (UPDATE p i (regs r l zero)) (\q. if cell 8 P q then store 8 (\x. 0) P v q else m q) ==> way f act h c p m
proof
  intro; note k0 regs_parts "r" "k" "zero"; cases k0
  have pe "p i = regs r k zero" { assumption }; have ce "counter (regs r k zero) = k" { assumption }; have be "bank (regs r k zero) = r" { assumption }; have le "WADD k 4 = l" { assumption }; have r2 "r 2 = v" { assumption }
  apply way_last "f" "act" "h" "c" "p" "m" "i" "2" "s" "P" "v" { assumption } { rewrite [pe, ce]; assumption } { rewrite [pe, be]; assumption } { assumption }
  { rewrite [pe, be]; unfold [aget_def, alim_def]; simp [r2]; apply word_same; assumption }
  rewrite [pe, regs_pass, le]; assumption
qed

theorem ways_ask: !f act h c p m i r k d e l s P v. i < c ==> p i = regs r k zero ==> act k = First 8 1 4 s ==> r s = P ==> r 2 = v ==> v < WORD ==> cell_ok 8 P ==> WADD k 4 = d ==> load 8 m P = v ==>
  act d = Quiet ==> f d = Sub 4 4 2 ==> WADD d 4 = e ==> act e = Quiet ==> f e = Ext (Cbr 1 1 4 18446744073709551608) ==> WADD e 4 = l ==>
  way f act h c (UPDATE p i (regs (UPDATE r 4 0) l zero)) m ==> way f act h c p m
proof
  intro; note k0 regs_parts "r" "k" "zero"; cases k0
  have pe "p i = regs r k zero" { assumption }; have ce "counter (regs r k zero) = k" { assumption }; have be "bank (regs r k zero) = r" { assumption }; have de "WADD k 4 = d" { assumption }; have sp "r s = P" { assumption }; have r2 "r 2 = v" { assumption }
  have g "gain (regs r k zero) 4 v = regs (UPDATE r 4 v) (WADD k 4) zero" { apply regs_gain; assumption }
  have l2 "(WSUB v v = 0 <=> v = v) /\ WSUB v v < WORD" { apply gone >> assumption }; cases l2; have z "WSUB v v = 0 <=> v = v" { assumption }; have wz "WSUB v v = 0" { rewrite [z] }
  apply way_first "f" "act" "h" "c" "p" "m" "i" "4" "s" "v" { assumption } { rewrite [pe, ce]; assumption } { rewrite [pe, be, sp]; assumption } { rewrite [pe, be, sp]; assumption }
  rewrite [pe, g, de]
  have fd "f d = Sub 4 4 2" { assumption }; have ee "WADD d 4 = e" { assumption }; have fe "f e = Ext (Cbr 1 1 4 18446744073709551608)" { assumption }; have el "WADD e 4 = l" { assumption }
  have u4 "UPDATE r 4 v 4 = v" { rewrite [update_at] }; have u2 "UPDATE r 4 v 2 = v" { have o "UPDATE r 4 v 2 = r 2" { apply update_off; arith }; rewrite [o, r2] }
  have s1 "!g R W. step (regs (UPDATE r 4 v) d g) f R W = regs (UPDATE r 4 0) e g" { intro; unfold [regs_def]; rewrite [step_def, fd, go_def, ee, u4, u2, wz, over_again] }
  have s2 "!g R W. step (regs (UPDATE r 4 0) e g) f R W = regs (UPDATE r 4 0) l g"
  { intro; have r4 "aget 1 (UPDATE r 4 0) 4 = 0" { unfold [aget_def, alim_def]; simp [update_at]; apply word_same; unfold [WORD_def]; arith }
    unfold [regs_def]; rewrite [step_def, fe, go_def, ago_def, r4, el]; simp }
  apply ways_quiet "f" "act" "h" "c" "UPDATE p i (regs (UPDATE r 4 v) d zero)" "m" "i" "UPDATE r 4 v" "d" "UPDATE r 4 0" "e" { assumption } { rewrite [update_at] } { assumption } { assumption }
  rewrite [over_mach]
  apply ways_quiet "f" "act" "h" "c" "UPDATE p i (regs (UPDATE r 4 0) e zero)" "m" "i" "UPDATE r 4 0" "e" "UPDATE r 4 0" "l" { assumption } { rewrite [update_at] } { assumption } { assumption }
  rewrite [over_mach]; assumption
qed
