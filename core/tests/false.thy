define typed_map (m:hol -> hol) = (!n t. sorted t 0 ==> term (m (Free n t)) /\ typeof (m (Free n t)) = t);

define plain (P:(hol -> bool) -> hol -> bool) =
  ((!G p. provable G p ==> P G p) /\
  (!G a b c. P G (eq a b) /\ P G (eq b c) ==> P G (eq a c)) /\
  (!G f g a b. P G (eq f g) /\ P G (eq a b) /\ prop (eq (Comb f a) (Comb g b)) ==> P G (eq (Comb f a) (Comb g b))) /\
  (!G p q. P G (eq p q) /\ P G p ==> P G q) /\
  (!G p q. P (\h. G h \/ h = q) p /\ P (\h. G h \/ h = p) q ==> P G (eq p q)) /\
  (!G H p m. P G p /\ (!h. G h ==> H (inst h m)) /\ (!n t. sorted t 0 ==> term (m (Free n t)) /\ typeof (m (Free n t)) = t) ==> P H (inst p m)) /\
  (!G H p m. P G p /\ (!h. G h ==> H (retype h m)) /\ (!n. sorted (m (Tyvar n)) 0) ==> P H (retype p m)));

define all_proved (P:(hol -> bool) -> hol -> bool) = (!p. prop p ==> P (\h. F) p);

define inst_loose (P:(hol -> bool) -> hol -> bool) =
  (!G H p m. P G p /\ (!h. G h ==> H (inst h m)) ==> P H (inst p m));

define abs_loose (P:(hol -> bool) -> hol -> bool) =
  (!G n t a b. P G (eq a b) /\ sorted t 0 ==> P G (eq (Lam t (bind a (Free n t) 0)) (Lam t (bind b (Free n t) 0))));

define cast_loose (P:(hol -> bool) -> hol -> bool) =
  (!G p m. P G p /\ (!n. sorted (m (Tyvar n)) 0) ==> P G (retype p m));

define define_loose (P:(hol -> bool) -> hol -> bool) =
  (!G t. prop (eq (Con 1 t (typeof t)) t) ==> P G (eq (Con 1 t (typeof t)) t));

define type_loose (P:(hol -> bool) -> hol -> bool) =
  ((!G n p w v a. (!x. ~free p x) /\ (!x. tyfree p x ==> tyfree v x) /\ prop (eq (Comb (absof n p w v) (Comb (repof n p w v) a)) a) ==>
    P G (eq (Comb (absof n p w v) (Comb (repof n p w v) a)) a)) /\
  (!G n p w v a. (!x. ~free p x) /\ (!x. tyfree p x ==> tyfree v x) /\ prop (eq (Comb p a) (eq (Comb (repof n p w v) (Comb (absof n p w v) a)) a)) ==>
    P G (eq (Comb p a) (eq (Comb (repof n p w v) (Comb (absof n p w v) a)) a))));

define cast_define_loose (P:(hol -> bool) -> hol -> bool) =
  (!G t. prop (eq (Con 1 t (typeof t)) t) /\ (!x. ~free t x) ==> P G (eq (Con 1 t (typeof t)) t));

define Id = Lam Bool (Bound 0 Bool);

define True = eq Id Id;

theorem ours_plain: plain provable
proof
  unfold [plain_def]; conjs { intro; assumption } { intro; apply provable_rule4 "G" "a" "b" "c" >> assumption } { intro; apply provable_rule5 >> assumption }
    { intro; apply provable_rule8 "G" "p" >> assumption } { intro; apply provable_rule9 >> assumption } { intro; apply provable_rule10 "G" >> assumption } { intro; apply provable_rule11 "G" >> assumption }
qed

theorem eq_prop: !a b. term a /\ term b /\ typeof b = typeof a /\ sorted (typeof a) 0 ==> prop (eq a b)
proof
  intro; unfold_at h1 [term_def]; unfold_at h2 [term_def]
  unfold [prop_def, term_def, eq_def, sorted_def, below_def, typeof_def, range_def, Bool_def]; simp
qed

theorem true_term: term True /\ typeof True = Bool
proof unfold [True_def, Id_def, eq_def, term_def, sorted_def, below_def, typeof_def, range_def, bounds_def, Bool_def]; simp qed
theorem refl_in: !P G a. plain P /\ term a /\ sorted (typeof a) 0 ==> P G (eq a a)
proof
  intro; unfold_at h1 [plain_def]; apply h1; apply provable_rule3; apply eq_prop; conjs >> { assumption | rewrite [reflexive] }
qed

theorem comb_term: !f a r. term f /\ term a /\ typeof f = Arrow (typeof a) r ==> term (Comb f a) /\ typeof (Comb f a) = r
proof
  intro; unfold_at h1 [term_def]; unfold_at h2 [term_def]
  unfold [term_def, sorted_def, below_def, typeof_def]; rewrite [h3]; unfold [range_def]; conjs >> { assumption | rewrite [reflexive] }
qed

theorem comb_in: !P G f g a b. plain P /\ P G (eq f g) /\ P G (eq a b) /\ prop (eq (Comb f a) (Comb g b)) ==> P G (eq (Comb f a) (Comb g b))
proof intro; unfold_at h1 [plain_def]; apply h6 >> assumption qed

theorem trans_in: !P G a b c. plain P /\ P G (eq a b) /\ P G (eq b c) ==> P G (eq a c)
proof intro; unfold_at h1 [plain_def]; apply h4 "G" "a" "b" "c" >> assumption qed

theorem eqmp_in: !P G p q. plain P /\ P G (eq p q) /\ P G p ==> P G q
proof intro; unfold_at h1 [plain_def]; apply h6 "G" "p" "q" >> assumption qed

theorem sym_in: !P G a b. plain P /\ term a /\ term b /\ typeof b = typeof a /\ sorted (typeof a) 0 /\ P G (eq a b) ==> P G (eq b a)
proof
  intro
  have same "P G (eq a a)" { apply refl_in >> assumption }
  have con "term (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) /\ typeof (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) = Arrow (typeof a) (Arrow (typeof a) Bool)" { unfold [term_def, sorted_def, below_def, typeof_def, Bool_def]; simp; assumption }
  cases con
  have one "P G (eq (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))))"
    { apply refl_in >> { assumption | { rewrite [h8]; unfold [sorted_def, Bool_def]; simp; assumption } } }
  have ca "term (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) a) /\ typeof (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) a) = Arrow (typeof a) Bool" { apply comb_term >> assumption }
  have cb "term (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) b) /\ typeof (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) b) = Arrow (typeof a) Bool" { apply comb_term >> { assumption | { rewrite [h4]; assumption } } }
  cases ca; cases cb
  have srt "sorted (Arrow (typeof a) Bool) 0" { unfold [sorted_def, Bool_def]; simp; assumption }
  have two "P G (eq (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) a) (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) b))" { apply comb_in >> { assumption | { apply eq_prop; conjs >> { assumption | rewrite [h10, h12] | { rewrite [h10]; assumption } } } } }
  have da "term (Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) a) a) /\ typeof (Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) a) a) = Bool" { apply comb_term >> assumption }
  have db "term (Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) b) a) /\ typeof (Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) b) a) = Bool" { apply comb_term >> assumption }
  cases da; cases db
  have three "P G (eq (Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) a) a) (Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) b) a))" { apply comb_in >> { assumption | { apply eq_prop; conjs >> { assumption | rewrite [h14, h16] | { rewrite [h14]; unfold [Bool_def, sorted_def]; simp } } } } }
  have sa "Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) a) a = eq a a" { rewrite [eq_def] }
  have sb "Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) b) a = eq b a" { rewrite [eq_def, h4] }
  unfold_at three [sa, sb]
  apply eqmp_in "P" "G" "eq a a" >> assumption
qed

theorem lam_term: !a b. term a /\ typeof a = Bool /\ bounds a 0 Bool /\ below a 1 /\ term b /\ typeof b = Bool ==> term (Comb (Lam Bool a) b) /\ typeof (Comb (Lam Bool a) b) = Bool
proof
  intro
  have ta "sorted a 2" { unfold_at h1 [term_def]; assumption }
  have l "term (Lam Bool a) /\ typeof (Lam Bool a) = Arrow Bool Bool" { unfold [term_def, sorted_def, below_def, typeof_def]; rewrite [h2]; conjs >> { assumption | rewrite [reflexive] | { unfold [Bool_def, sorted_def]; simp } } }
  cases l; apply comb_term >> { assumption | { rewrite [h6]; assumption } }
qed

theorem const_in: !P G a b. plain P /\ term a /\ typeof a = Bool /\ bounds a 0 Bool /\ below a 1 /\ term b /\ typeof b = Bool /\ fill a b 0 = a ==>
  P G (eq (Comb (Lam Bool a) b) a) /\ P G (eq a (Comb (Lam Bool a) b))
proof
  intro
  have t "term (Comb (Lam Bool a) b) /\ typeof (Comb (Lam Bool a) b) = Bool" { apply lam_term >> assumption }
  cases t
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have pr "prop (eq (Comb (Lam Bool a) b) a)" { apply eq_prop; conjs >> { assumption | rewrite [h3, h10] | { rewrite [h10]; assumption } } }
  have one "provable G (eq (Comb (Lam Bool a) b) (fill a b 0))" { apply provable_rule7; rewrite [h8]; assumption }
  unfold_at one [h8]
  have first "P G (eq (Comb (Lam Bool a) b) a)" { unfold_at h1 [plain_def]; apply h1; assumption }
  split { assumption } { apply sym_in >> { assumption | rewrite [h3, h10] | { rewrite [h10]; assumption } } }
qed

theorem id_in: !P G b. plain P /\ term b /\ typeof b = Bool ==> P G (eq (Comb Id b) b) /\ P G (eq b (Comb Id b)) /\ term (Comb Id b) /\ typeof (Comb Id b) = Bool
proof
  intro
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have il "term Id /\ typeof Id = Arrow Bool Bool" { unfold [Id_def, term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  cases il
  have t "term (Comb Id b) /\ typeof (Comb Id b) = Bool" { apply comb_term >> { assumption | { rewrite [h3]; assumption } } }
  cases t
  have pr "prop (eq (Comb Id b) b)" { apply eq_prop; conjs >> { assumption | rewrite [h3, h7] | { rewrite [h7]; assumption } } }
  have fi "fill (Bound 0 Bool) b 0 = b" { simp [fill_def] }
  have one "provable G (eq (Comb (Lam Bool (Bound 0 Bool)) b) (fill (Bound 0 Bool) b 0))" { apply provable_rule7; rewrite [fi]; unfold_at pr [Id_def]; assumption }
  have back "Lam Bool (Bound 0 Bool) = Id" { rewrite [Id_def] }
  unfold_at one [fi, back]
  have first "P G (eq (Comb Id b) b)" { unfold_at h1 [plain_def]; apply h1; assumption }
  conjs { assumption } { apply sym_in >> { assumption | rewrite [h3, h7] | { rewrite [h7]; assumption } } } { assumption } { assumption }
qed

theorem true_in: !P G. plain P ==> P G True
proof
  intro; have il "term Id /\ typeof Id = Arrow Bool Bool" { unfold [Id_def, term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  cases il; unfold [True_def]; apply refl_in >> { assumption | { rewrite [h3]; unfold [Bool_def, sorted_def]; simp } }
qed

theorem map_self: typed_map (\x. x)
proof unfold [typed_map_def]; intro; unfold [term_def, sorted_def, below_def, typeof_def]; simp; assumption qed

theorem free_same: !n k t u. Free n t = Free k u ==> n = k /\ t = u
proof intro; simp_at h1; split >> assumption qed

theorem map_more: !m u k t. typed_map m /\ term u /\ typeof u = t ==> typed_map (\x. if x = Free k t then u else m x)
proof
  intro; unfold_at h1 [typed_map_def]; unfold [typed_map_def]; intro
  cases "Free n t' = Free k t" { have e "Free n t' = Free k t" { assumption }; note z free_same "n" "k" "t'" "t"
      have both "n = k /\ t' = t" { meson }; have f "t' = t" { cases both; assumption }; simp [e, f, h3]; assumption }
  { have e "~(Free n t' = Free k t)" { assumption }; simp [e]; apply h1; assumption }
qed

theorem inst_in: !P G H p m. plain P /\ P G p /\ (!h. G h ==> H (inst h m)) /\ typed_map m ==> P H (inst p m)
proof intro; unfold_at h4 [typed_map_def]; unfold_at h1 [plain_def]; apply h9 "G" >> assumption qed

theorem inst_false: !P. plain P /\ inst_loose P ==> all_proved P
proof
  unfold [all_proved_def]; intro; unfold_at h3 [prop_def]
  have xt "term (Free 0 Bool) /\ typeof (Free 0 Bool) = Bool /\ bounds (Free 0 Bool) 0 Bool /\ below (Free 0 Bool) 1" { unfold [term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  have yt "term (Free 1 Bool) /\ typeof (Free 1 Bool) = Bool" { unfold [term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  cases xt; cases yt; note tt true_term; cases tt
  have both "P (\h. F) (eq (Comb (Lam Bool (Free 0 Bool)) (Free 1 Bool)) (Free 0 Bool)) /\ P (\h. F) (eq (Free 0 Bool) (Comb (Lam Bool (Free 0 Bool)) (Free 1 Bool)))" { apply const_in >> { assumption | simp [fill_def] } }
  cases both
  unfold_at h2 [inst_loose_def]
  have left "P (\h. F) (inst (eq (Comb (Lam Bool (Free 0 Bool)) (Free 1 Bool)) (Free 0 Bool)) (\x. if x = (Free 0 Bool) then (Bound 0 Bool) else True))" { apply h2 "(\h. F)" >> { assumption | { intro; absurd } } }
  have right "P (\h. F) (inst (eq (Free 0 Bool) (Comb (Lam Bool (Free 0 Bool)) (Free 1 Bool))) (\x. if x = (Free 0 Bool) then (Bound 0 Bool) else p))" { apply h2 "(\h. F)" >> { assumption | { intro; absurd } } }
  have wl "inst (eq (Comb (Lam Bool (Free 0 Bool)) (Free 1 Bool)) (Free 0 Bool)) (\x. if x = (Free 0 Bool) then (Bound 0 Bool) else True) = eq (Comb Id True) (Bound 0 Bool)" { unfold [Id_def]; simp [eq_def, inst_def, typeof_def, range_def] }
  have wr "inst (eq (Free 0 Bool) (Comb (Lam Bool (Free 0 Bool)) (Free 1 Bool))) (\x. if x = (Free 0 Bool) then (Bound 0 Bool) else p) = eq (Bound 0 Bool) (Comb Id p)" { unfold [Id_def]; simp [eq_def, inst_def, typeof_def] }
  unfold_at left [wl]; unfold_at right [wr]
  note it id_in "P" "(\h. F)" "True"; note ip id_in "P" "(\h. F)" "p"
  have a "P (\h. F) (eq True (Comb Id True))" { meson }
  have b "P (\h. F) (eq (Comb Id p) p)" { meson }
  have c "P (\h. F) (eq True (Bound 0 Bool))" { apply trans_in "P" "(\h. F)" "True" "Comb Id True" >> assumption }
  have d "P (\h. F) (eq (Bound 0 Bool) p)" { apply trans_in "P" "(\h. F)" "(Bound 0 Bool)" "Comb Id p" >> assumption }
  have e "P (\h. F) (eq True p)" { apply trans_in "P" "(\h. F)" "True" "(Bound 0 Bool)" >> assumption }
  apply eqmp_in "P" "(\h. F)" "True" >> { assumption | { apply true_in; assumption } }
qed

theorem define_false: !P. plain P /\ define_loose P ==> all_proved P
proof
  unfold [all_proved_def]; intro; unfold_at h3 [prop_def]; note tt true_term; cases tt
  have c "term (Con 1 (Free 0 Bool) Bool) /\ typeof (Con 1 (Free 0 Bool) Bool) = Bool" { unfold [term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  have x "term (Free 0 Bool) /\ typeof (Free 0 Bool) = Bool" { unfold [term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  cases c; cases x
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have one "P (\h. F) (eq (Con 1 (Free 0 Bool) (typeof (Free 0 Bool))) (Free 0 Bool))" { unfold_at h2 [define_loose_def]; apply h2; rewrite [h10]; apply eq_prop; conjs >> { assumption | rewrite [h8, h10] | { rewrite [h8]; assumption } } }
  unfold_at one [h10]
  have at "!v. term v /\ typeof v = Bool ==> P (\h. F) (eq (Con 1 (Free 0 Bool) Bool) v)"
    { intro
      have z "P (\h. F) (inst (eq (Con 1 (Free 0 Bool) Bool) (Free 0 Bool)) (\x. if x = (Free 0 Bool) then v else (\x. x) x))"
        { apply inst_in "P" "(\h. F)" >> { assumption | { intro; absurd } | { apply map_more >> { apply map_self | assumption } } } }
      have w "inst (eq (Con 1 (Free 0 Bool) Bool) (Free 0 Bool)) (\x. if x = (Free 0 Bool) then v else (\x. x) x) = eq (Con 1 (Free 0 Bool) Bool) v" { simp [eq_def, inst_def, typeof_def] }
      unfold_at z [w]; assumption }
  have a "P (\h. F) (eq (Con 1 (Free 0 Bool) Bool) True)" { apply at >> assumption }
  have b "P (\h. F) (eq (Con 1 (Free 0 Bool) Bool) p)" { apply at >> assumption }
  have c "P (\h. F) (eq True (Con 1 (Free 0 Bool) Bool))" { apply sym_in >> { assumption | rewrite [h6, h8] | { rewrite [h8]; assumption } } }
  have d "P (\h. F) (eq True p)" { apply trans_in "P" "(\h. F)" "True" "Con 1 (Free 0 Bool) Bool" >> assumption }
  apply eqmp_in "P" "(\h. F)" "True" >> { assumption | { apply true_in; assumption } }
qed

theorem cut_in: !P p q. plain P /\ provable (\h. F) q /\ P (\h. F \/ h = q) p ==> P (\h. F) p
proof
  intro
  have w "provable (\h. F \/ h = p) q" { apply provable_rule2 "(\h. F)" { assumption } { intro; absurd } }
  have two "P (\h. F \/ h = p) q" { unfold_at h1 [plain_def]; apply h1; assumption }
  have one "P (\h. F) q" { unfold_at h1 [plain_def]; apply h1; assumption }
  have e "P (\h. F) (eq q p)" { unfold_at h1 [plain_def]; apply h7 >> assumption }
  apply eqmp_in "P" "(\h. F)" "q" >> assumption
qed

theorem abs_false: !P. plain P /\ abs_loose P ==> all_proved P
proof
  unfold [all_proved_def]; intro; unfold_at h3 [prop_def]; note tt true_term; cases tt
  have x "term (Free 0 Bool) /\ typeof (Free 0 Bool) = Bool" { unfold [term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  cases x
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have px "prop (eq True (Free 0 Bool))" { apply eq_prop; conjs >> { assumption | rewrite [h6, h8] | { rewrite [h6]; assumption } } }
  have as "provable (\h. F \/ h = eq True (Free 0 Bool)) (eq True (Free 0 Bool))" { apply provable_rule1 >> { assumption | { right; rewrite [reflexive] } } }
  have one "P (\h. F \/ h = eq True (Free 0 Bool)) (eq True (Free 0 Bool))" { unfold_at h1 [plain_def]; apply h1; assumption }
  have two "P (\h. F \/ h = eq True (Free 0 Bool)) (eq (Lam Bool (bind True (Free 0 Bool) 0)) (Lam Bool (bind (Free 0 Bool) (Free 0 Bool) 0)))" { unfold_at h2 [abs_loose_def]; apply h2 >> assumption }
  have w "eq (Lam Bool (bind True (Free 0 Bool) 0)) (Lam Bool (bind (Free 0 Bool) (Free 0 Bool) 0)) = eq (Lam Bool True) Id" { unfold [True_def, Id_def, eq_def]; simp [bind_def, typeof_def] }
  unfold_at two [w]
  have three "P (\h. F \/ h = eq True True) (inst (eq (Lam Bool True) Id) (\x. if x = (Free 0 Bool) then True else (\x. x) x))"
    { apply inst_in "P" "\h. F \/ h = eq True (Free 0 Bool)" >> { assumption | { apply map_more >> { apply map_self | assumption } } | { intro; right; cases h10 { absurd } { rewrite [h10]; unfold [True_def, Id_def]; simp [eq_def, inst_def, typeof_def, range_def] } } } }
  have wi "inst (eq (Lam Bool True) Id) (\x. if x = (Free 0 Bool) then True else (\x. x) x) = eq (Lam Bool True) Id" { unfold [True_def, Id_def]; simp [eq_def, inst_def, typeof_def] }
  unfold_at three [wi]
  have su "term (Lam Bool True) /\ typeof (Lam Bool True) = Arrow Bool Bool" { unfold [True_def, Id_def, eq_def, range_def, term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  cases su
  have k "P (\h. F \/ h = eq True True) (eq (Comb (Lam Bool True) p) True) /\ P (\h. F \/ h = eq True True) (eq True (Comb (Lam Bool True) p))"
    { apply const_in >> { assumption | { unfold [True_def, Id_def, eq_def]; simp [bounds_def, below_def, fill_def, typeof_def] } } }
  have kt "term (Comb (Lam Bool True) p) /\ typeof (Comb (Lam Bool True) p) = Bool" { apply comb_term >> { assumption | { rewrite [h4]; assumption } } }
  have ip "P (\h. F \/ h = eq True True) (eq (Comb Id p) p) /\ P (\h. F \/ h = eq True True) (eq p (Comb Id p)) /\ term (Comb Id p) /\ typeof (Comb Id p) = Bool" { apply id_in >> assumption }
  cases k; cases kt; cases ip
  have pp "P (\h. F \/ h = eq True True) (eq p p)" { apply refl_in >> { assumption | { rewrite [h4]; assumption } } }
  have app "P (\h. F \/ h = eq True True) (eq (Comb (Lam Bool True) p) (Comb Id p))"
    { apply comb_in >> { assumption | { apply eq_prop; conjs >> { assumption | { rewrite [h14]; assumption } | { rewrite [h14]; assumption } | meson } } } }
  have a "P (\h. F \/ h = eq True True) (eq True (Comb Id p))" { apply trans_in "P" "\h. F \/ h = eq True True" "True" "Comb (Lam Bool True) p" >> assumption }
  have b "P (\h. F \/ h = eq True True) (eq True p)" { apply trans_in "P" "\h. F \/ h = eq True True" "True" "Comb Id p" >> assumption }
  have c "P (\h. F \/ h = eq True True) p" { apply eqmp_in "P" "\h. F \/ h = eq True True" "True" >> { assumption | { apply true_in; assumption } } }
  apply cut_in "P" "p" "eq True True" >> { assumption | { apply provable_rule3; apply eq_prop; conjs >> { assumption | rewrite [reflexive] | { rewrite [h6]; assumption } } } }
qed

theorem cast_false: !P. plain P /\ cast_loose P ==> all_proved P
proof
  unfold [all_proved_def]; intro; unfold_at h3 [prop_def]; note tt true_term; cases tt
  have x "term (Free 0 (Tyvar 0)) /\ typeof (Free 0 (Tyvar 0)) = Tyvar 0 /\ term (Free 1 (Tyvar 0)) /\ typeof (Free 1 (Tyvar 0)) = Tyvar 0 /\ sorted (Tyvar 0) 0" { unfold [term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  cases x
  have px "prop (eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0)))" { apply eq_prop; conjs >> { assumption | rewrite [h8, h10] | { rewrite [h8]; assumption } } }
  have as "provable (\h. F \/ h = eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0))) (eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0)))" { apply provable_rule1 >> { assumption | { right; rewrite [reflexive] } } }
  have one "P (\h. F \/ h = eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0))) (eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0)))" { unfold_at h1 [plain_def]; apply h1; assumption }
  have two "P (\h. F \/ h = eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0))) (retype (eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0))) (\t. Bool))" { unfold_at h2 [cast_loose_def]; apply h2 { assumption } { intro; unfold [Bool_def, sorted_def]; simp } }
  have w "retype (eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0))) (\t. Bool) = eq (Free 0 Bool) (Free 1 Bool)" { unfold [Bool_def]; simp [eq_def, retype_def, typeof_def, Bool_def] }
  unfold_at two [w]
  have three "P (\h. F \/ h = eq (Free 0 (Tyvar 0)) (Free 0 (Tyvar 0))) (inst (eq (Free 0 Bool) (Free 1 Bool)) (\x. if x = (Free 0 Bool) then True else (\x. if x = (Free 1 Bool) then p else (\x. if x = (Free 1 (Tyvar 0)) then (Free 0 (Tyvar 0)) else (\x. x) x) x) x))"
    { apply inst_in "P" "\h. F \/ h = eq (Free 0 (Tyvar 0)) (Free 1 (Tyvar 0))" >> { assumption | { apply map_more >> { assumption | { apply map_more >> { assumption | { apply map_more >> { apply map_self | assumption } } } } } }
      | { intro; right; cases h13 { absurd } { rewrite [h13]; unfold [Bool_def]; simp [eq_def, inst_def, typeof_def] } } } }
  have wi "inst (eq (Free 0 Bool) (Free 1 Bool)) (\x. if x = (Free 0 Bool) then True else (\x. if x = (Free 1 Bool) then p else (\x. if x = (Free 1 (Tyvar 0)) then (Free 0 (Tyvar 0)) else (\x. x) x) x) x) = eq True p" { simp [eq_def, inst_def, typeof_def, h6] }
  unfold_at three [wi]
  have c "P (\h. F \/ h = eq (Free 0 (Tyvar 0)) (Free 0 (Tyvar 0))) p" { apply eqmp_in "P" "\h. F \/ h = eq (Free 0 (Tyvar 0)) (Free 0 (Tyvar 0))" "True" >> { assumption | { apply true_in; assumption } } }
  apply cut_in "P" "p" "eq (Free 0 (Tyvar 0)) (Free 0 (Tyvar 0))" >> { assumption | { apply provable_rule3; apply eq_prop; conjs >> { assumption | rewrite [reflexive] | { rewrite [h8]; assumption } } } }
qed

define Never = eq Id (Lam Bool True);

define Nothing = Lam Bool Never;

define Fresh = Tyapp (Made 0 (Comb Nothing True) Tnil) Tnil;

theorem never_false: !P p. plain P /\ term p /\ typeof p = Bool /\ P (\h. F) Never ==> P (\h. F) p
proof
  intro; note tt true_term; cases tt
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have k "P (\h. F) (eq (Comb (Lam Bool True) p) True) /\ P (\h. F) (eq True (Comb (Lam Bool True) p))"
    { apply const_in >> { assumption | { unfold [True_def, Id_def, eq_def]; simp [bounds_def, below_def, fill_def, typeof_def] } } }
  have su "term (Lam Bool True) /\ typeof (Lam Bool True) = Arrow Bool Bool" { unfold [True_def, Id_def, eq_def, range_def, term_def, sorted_def, below_def, typeof_def, bounds_def, Bool_def]; simp }
  cases su
  have kt "term (Comb (Lam Bool True) p) /\ typeof (Comb (Lam Bool True) p) = Bool" { apply comb_term >> { assumption | { rewrite [h3]; assumption } } }
  have ip "P (\h. F) (eq (Comb Id p) p) /\ P (\h. F) (eq p (Comb Id p)) /\ term (Comb Id p) /\ typeof (Comb Id p) = Bool" { apply id_in >> assumption }
  cases k; cases kt; cases ip
  have nv "P (\h. F) (eq Id (Lam Bool True))" { have g "P (\h. F) Never" { assumption }; unfold_at g [Never_def]; assumption }
  have pp "P (\h. F) (eq p p)" { apply refl_in >> { assumption | { rewrite [h3]; assumption } } }
  have app "P (\h. F) (eq (Comb Id p) (Comb (Lam Bool True) p))"
    { apply comb_in >> { assumption | { apply eq_prop; conjs >> { assumption | { rewrite [h12, h16, reflexive] } | { rewrite [h16]; assumption } } } } }
  have a "P (\h. F) (eq p (Comb (Lam Bool True) p))" { apply trans_in "P" "\h. F" "p" "Comb Id p" >> assumption }
  have b "P (\h. F) (eq p True)" { apply trans_in "P" "\h. F" "p" "Comb (Lam Bool True) p" >> assumption }
  have c "P (\h. F) (eq True p)" { apply sym_in >> { assumption | { rewrite [h3, h6, reflexive] } | { rewrite [h3]; assumption } } }
  apply eqmp_in "P" "\h. F" "True" >> { assumption | { apply true_in; assumption } }
qed

define To = absof 0 Nothing True Tnil;

define From = repof 0 Nothing True Tnil;

theorem to_from: term To /\ typeof To = Arrow Bool Fresh /\ term From /\ typeof From = Arrow Fresh Bool /\ sorted Fresh 0
proof
  note tt true_term; cases tt
  unfold [To_def, From_def, absof_def, repof_def, Fresh_def, term_def, sorted_def, below_def, typeof_def]; rewrite [h2]; unfold [Bool_def, sorted_def]; simp
qed

theorem type_false: !P. plain P /\ type_loose P ==> all_proved P
proof
  unfold [all_proved_def]; intro; unfold_at h3 [prop_def]; note tt true_term; cases tt; note ft to_from; cases ft
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have nt "term Nothing /\ typeof Nothing = Arrow Bool Bool /\ term Never /\ typeof Never = Bool /\ bounds Never 0 Bool /\ below Never 1" { unfold [Nothing_def, Never_def, Id_def, True_def, eq_def, typeof_def, range_def, bounds_def, below_def, term_def, sorted_def, Bool_def]; simp }
  cases nt
  have y "term (Comb To True) /\ typeof (Comb To True) = Fresh" { apply comb_term >> { assumption | { rewrite [h6]; assumption } } }
  cases y
  have a "term (Comb From (Comb To True)) /\ typeof (Comb From (Comb To True)) = Bool" { apply comb_term >> { assumption | { rewrite [h19]; assumption } } }
  cases a
  obtain "?y. y = Comb To True" { exists "Comb To True"; rewrite [reflexive] }
  have yn "Comb To True = y" { rewrite [h22, reflexive] }
  unfold_at h18 [yn]; unfold_at h19 [yn]; unfold_at h20 [yn]; unfold_at h21 [yn]
  obtain "?a. a = Comb From y" { exists "Comb From y"; rewrite [reflexive] }
  have an "Comb From y = a" { rewrite [h23, reflexive] }
  unfold_at h20 [an]; unfold_at h21 [an]
  have b "term (Comb To a) /\ typeof (Comb To a) = Fresh" { apply comb_term >> { assumption | { rewrite [h21]; assumption } } }
  cases b
  have c "term (Comb From (Comb To a)) /\ typeof (Comb From (Comb To a)) = Bool" { apply comb_term >> { assumption | { rewrite [h25]; assumption } } }
  cases c
  have none "(!x. ~free Nothing x) /\ (!x. tyfree Nothing x ==> tyfree Tnil x)" { split { intro; intro; unfold_at h28 [Nothing_def, Never_def, Id_def, True_def, eq_def, Bool_def]; simp_at h28 [free_def, typeof_def]; absurd } { intro; unfold_at h28 [Nothing_def, Never_def, Id_def, True_def, eq_def, Bool_def]; simp_at h28 [tyfree_def, typeof_def, range_def]; absurd } }
  cases none
  unfold_at h2 [type_loose_def]
  have pr "prop (eq (Comb To a) y)" { apply eq_prop; conjs >> { assumption | { rewrite [h19, h25, reflexive] } | { rewrite [h25]; assumption } } }
  have one "P (\h. F) (eq (Comb To a) y)"
  { rewrite [h23]; unfold [To_def, From_def]; apply h2 >> { assumption | { unfold_at pr [h23, To_def, From_def]; assumption } } }
  have ff "P (\h. F) (eq From From)" { apply refl_in >> { assumption | { rewrite [h10]; unfold [sorted_def]; conjs >> { assumption | rewrite [reflexive] } } } }
  have p2 "prop (eq (Comb From (Comb To a)) a)" { apply eq_prop; conjs >> { assumption | { rewrite [h21, h27, reflexive] } | { rewrite [h27]; assumption } } }
  have two "P (\h. F) (eq (Comb From (Comb To a)) (Comb From y))" { apply comb_in >> { assumption | { rewrite [an]; assumption } } }
  unfold_at two [an]
  have na "term (Comb Nothing a) /\ typeof (Comb Nothing a) = Bool" { apply comb_term >> { assumption | { rewrite [h21]; assumption } } }
  cases na
  have p3 "term (eq (Comb From (Comb To a)) a) /\ typeof (eq (Comb From (Comb To a)) a) = Bool" { unfold_at p2 [prop_def]; split >> assumption }
  cases p3
  have p4 "prop (eq (Comb Nothing a) (eq (Comb From (Comb To a)) a))" { apply eq_prop; conjs >> { assumption | { rewrite [h33, h35, reflexive] } | { rewrite [h33]; assumption } } }
  have three "P (\h. F) (eq (Comb Nothing a) (eq (Comb From (Comb To a)) a))"
  { unfold [To_def, From_def]; apply h30 >> { assumption | { unfold_at p4 [To_def, From_def]; assumption } } }
  have four "P (\h. F) (eq (eq (Comb From (Comb To a)) a) (Comb Nothing a))" { apply sym_in >> { assumption | { rewrite [h33, h35, reflexive] } | { rewrite [h33]; assumption } } }
  have five "P (\h. F) (Comb Nothing a)" { apply eqmp_in "P" "\h. F" "eq (Comb From (Comb To a)) a" >> assumption }
  have six "P (\h. F) (eq (Comb (Lam Bool Never) a) Never) /\ P (\h. F) (eq Never (Comb (Lam Bool Never) a))"
  { apply const_in >> { assumption | { unfold [Never_def, True_def, Id_def, eq_def, Bool_def]; simp [fill_def, typeof_def] } } }
  cases six
  have back "Lam Bool Never = Nothing" { rewrite [Nothing_def, reflexive] }
  have seven "P (\h. F) (eq (Comb (Lam Bool Never) a) Never)" { assumption }
  unfold_at seven [back]
  have last "P (\h. F) Never" { apply eqmp_in "P" "\h. F" "Comb Nothing a" >> assumption }
  apply never_false >> assumption
qed

define One = Tyapp (Made 0 (Comb Id True) Tnil) Tnil;

define Up = absof 0 Id True Tnil;

define Down = repof 0 Id True Tnil;

define pick t = Comb (Con 0 (Prim 1) (Arrow (Arrow t Bool) t)) (Lam t True);

define alike t = eq (Lam t (Bound 0 t)) (Lam t (pick t));

theorem up_down: term Up /\ typeof Up = Arrow Bool One /\ term Down /\ typeof Down = Arrow One Bool /\ sorted One 0
proof
  note tt true_term; cases tt
  unfold [Up_def, Down_def, absof_def, repof_def, One_def, term_def, sorted_def, below_def, typeof_def]; rewrite [h2]; unfold [Bool_def, sorted_def]; simp
qed

theorem pick_term: !t. sorted t 0 ==> term (pick t) /\ typeof (pick t) = t
proof
  intro; unfold [pick_def, True_def, Id_def, eq_def, term_def, sorted_def, below_def, typeof_def, range_def, bounds_def, Bool_def]; simp; conjs >> assumption
qed

theorem both_ways: !p q. provable (\h. F) p /\ provable (\h. F) q /\ prop p /\ prop q ==> provable (\h. F) (eq p q)
proof
  intro; apply provable_rule9 >> { apply provable_rule2 "\h. F" >> { assumption | { intro; absurd } } }
qed

theorem alone: !x. term x /\ typeof x = One ==> provable (\h. F) (eq x (Comb Up True))
proof
  intro; note pl ours_plain; note tt true_term; cases tt; note ft up_down; cases ft
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have a "term (Comb Down x) /\ typeof (Comb Down x) = Bool" { apply comb_term >> { assumption | { rewrite [h2]; assumption } } }
  cases a
  have b "term (Comb Up (Comb Down x)) /\ typeof (Comb Up (Comb Down x)) = One" { apply comb_term >> { assumption | { rewrite [h11]; assumption } } }
  cases b
  have c "term (Comb Down (Comb Up (Comb Down x))) /\ typeof (Comb Down (Comb Up (Comb Down x))) = Bool" { apply comb_term >> { assumption | { rewrite [h13]; assumption } } }
  cases c
  have u "term (Comb Up True) /\ typeof (Comb Up True) = One" { apply comb_term >> { assumption | { rewrite [h4]; assumption } } }
  cases u
  have tr "provable (\h. F) True" { apply true_in; assumption }
  have it "provable (\h. F) (eq (Comb Id True) True) /\ provable (\h. F) (eq True (Comb Id True)) /\ term (Comb Id True) /\ typeof (Comb Id True) = Bool" { apply id_in >> assumption }
  cases it
  have wit "provable (\h. F) (Comb Id True)" { apply eqmp_in "provable" "\h. F" "True" >> assumption }
  have none "(!x. ~free Id x) /\ (!x. tyfree Id x ==> tyfree Tnil x)" { split { intro; intro; unfold_at h22 [Id_def, Bool_def]; simp_at h22 [free_def]; absurd } { intro; unfold_at h22 [Id_def, Bool_def]; simp_at h22 [tyfree_def]; absurd } }
  cases none
  have p1 "prop (eq (Comb Up (Comb Down x)) x)" { apply eq_prop; conjs >> { assumption | { rewrite [h2, h13, reflexive] } | { rewrite [h13]; assumption } } }
  have one "provable (\h. F) (eq (Comb Up (Comb Down x)) x)"
  { unfold [Up_def, Down_def]; apply provable_rule13 >> { assumption | { unfold_at p1 [Up_def, Down_def]; assumption } } }
  have ff "provable (\h. F) (eq Down Down)" { apply refl_in >> { assumption | { rewrite [h8]; unfold [sorted_def]; conjs >> { assumption | rewrite [reflexive] } } } }
  have p2 "prop (eq (Comb Down (Comb Up (Comb Down x))) (Comb Down x))" { apply eq_prop; conjs >> { assumption | { rewrite [h11, h15, reflexive] } | { rewrite [h15]; assumption } } }
  have two "provable (\h. F) (eq (Comb Down (Comb Up (Comb Down x))) (Comb Down x))" { apply comb_in >> assumption }
  have ia "provable (\h. F) (eq (Comb Id (Comb Down x)) (Comb Down x)) /\ provable (\h. F) (eq (Comb Down x) (Comb Id (Comb Down x))) /\ term (Comb Id (Comb Down x)) /\ typeof (Comb Id (Comb Down x)) = Bool" { apply id_in >> assumption }
  cases ia
  have p3 "term (eq (Comb Down (Comb Up (Comb Down x))) (Comb Down x)) /\ typeof (eq (Comb Down (Comb Up (Comb Down x))) (Comb Down x)) = Bool" { unfold_at p2 [prop_def]; split >> assumption }
  cases p3
  have p4 "prop (eq (Comb Id (Comb Down x)) (eq (Comb Down (Comb Up (Comb Down x))) (Comb Down x)))" { apply eq_prop; conjs >> { assumption | { rewrite [h27, h29, reflexive] } | { rewrite [h27]; assumption } } }
  have three "provable (\h. F) (eq (Comb Id (Comb Down x)) (eq (Comb Down (Comb Up (Comb Down x))) (Comb Down x)))"
  { unfold [Up_def, Down_def]; apply provable_rule14 >> { assumption | { unfold_at p4 [Up_def, Down_def]; assumption } } }
  have four "provable (\h. F) (eq (eq (Comb Down (Comb Up (Comb Down x))) (Comb Down x)) (Comb Id (Comb Down x)))" { apply sym_in >> { assumption | { rewrite [h27, h29, reflexive] } | { rewrite [h27]; assumption } } }
  have five "provable (\h. F) (Comb Id (Comb Down x))" { apply eqmp_in "provable" "\h. F" "eq (Comb Down (Comb Up (Comb Down x))) (Comb Down x)" >> assumption }
  have six "provable (\h. F) (Comb Down x)" { apply eqmp_in "provable" "\h. F" "Comb Id (Comb Down x)" >> assumption }
  have same "provable (\h. F) (eq (Comb Down x) True)" { apply both_ways >> { assumption | { unfold [prop_def]; split >> assumption } } }
  have uu "provable (\h. F) (eq Up Up)" { apply refl_in >> { assumption | { rewrite [h6]; unfold [sorted_def]; conjs >> { assumption | rewrite [reflexive] } } } }
  have p5 "prop (eq (Comb Up (Comb Down x)) (Comb Up True))" { apply eq_prop; conjs >> { assumption | { rewrite [h13, h17, reflexive] } | { rewrite [h13]; assumption } } }
  have seven "provable (\h. F) (eq (Comb Up (Comb Down x)) (Comb Up True))" { apply comb_in >> assumption }
  have eight "provable (\h. F) (eq x (Comb Up (Comb Down x)))" { apply sym_in >> { assumption | { rewrite [h2, h13, reflexive] } | { rewrite [h13]; assumption } } }
  apply trans_in "provable" "\h. F" "x" "Comb Up (Comb Down x)" >> assumption
qed

theorem alike_one: provable (\h. F) (alike One)
proof
  note pl ours_plain; note ft up_down; cases ft
  have fx "term (Free 0 One) /\ typeof (Free 0 One) = One" { unfold [term_def, sorted_def, below_def, typeof_def]; conjs >> { assumption | rewrite [reflexive] } }
  have pk "term (pick One) /\ typeof (pick One) = One" { apply pick_term; assumption }
  have uu "term (Comb Up True) /\ typeof (Comb Up True) = One" { note tt true_term; cases tt; apply comb_term >> { assumption | { rewrite [h7]; assumption } } }
  cases fx; cases pk; cases uu
  have a "provable (\h. F) (eq (Free 0 One) (Comb Up True))" { apply alone >> assumption }
  have b "provable (\h. F) (eq (pick One) (Comb Up True))" { apply alone >> assumption }
  have c "provable (\h. F) (eq (Comb Up True) (pick One))" { apply sym_in >> { assumption | { rewrite [h9, h11, reflexive] } | { rewrite [h9]; assumption } } }
  have d "provable (\h. F) (eq (Free 0 One) (pick One))" { apply trans_in "provable" "\h. F" "Free 0 One" "Comb Up True" >> assumption }
  have e "provable (\h. F) (eq (Lam One (bind (Free 0 One) (Free 0 One) 0)) (Lam One (bind (pick One) (Free 0 One) 0)))" { apply provable_rule6 >> { assumption | { intro; intro; absurd } } }
  have w "eq (Lam One (bind (Free 0 One) (Free 0 One) 0)) (Lam One (bind (pick One) (Free 0 One) 0)) = alike One" { unfold [alike_def, pick_def, True_def, Id_def, eq_def]; simp [bind_def, typeof_def] }
  unfold_at e [w]; assumption
qed

theorem alike_bool: !P p. plain P /\ term p /\ typeof p = Bool /\ P (\h. F) (alike Bool) ==> P (\h. F) p
proof
  intro; note tt true_term; cases tt
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have pk "term (pick Bool) /\ typeof (pick Bool) = Bool" { apply pick_term; assumption }
  cases pk
  have kb "bounds (pick Bool) 0 Bool /\ below (pick Bool) 1" { unfold [pick_def, True_def, Id_def, eq_def, Bool_def]; simp [bounds_def, below_def, typeof_def, range_def] }
  have kf "!x. fill (pick Bool) x 0 = pick Bool" { intro; unfold [pick_def, True_def, Id_def, eq_def, Bool_def]; simp [fill_def, typeof_def, range_def] }
  cases kb
  have al "P (\h. F) (eq Id (Lam Bool (pick Bool)))" { have g "P (\h. F) (alike Bool)" { assumption }; have e "alike Bool = eq Id (Lam Bool (pick Bool))" { rewrite [alike_def, Id_def, reflexive] }; unfold_at g [e]; assumption }
  have all "!q. term q /\ typeof q = Bool ==> P (\h. F) (eq q (pick Bool))"
  { intro
    have k "P (\h. F) (eq (Comb (Lam Bool (pick Bool)) q) (pick Bool)) /\ P (\h. F) (eq (pick Bool) (Comb (Lam Bool (pick Bool)) q))" { apply const_in >> { assumption | apply kf } }
    have ip "P (\h. F) (eq (Comb Id q) q) /\ P (\h. F) (eq q (Comb Id q)) /\ term (Comb Id q) /\ typeof (Comb Id q) = Bool" { apply id_in >> assumption }
    have kt "term (Comb (Lam Bool (pick Bool)) q) /\ typeof (Comb (Lam Bool (pick Bool)) q) = Bool" { apply lam_term >> assumption }
    cases k; cases ip; cases kt
    have qb "typeof q = Bool" { assumption }
    have qq "P (\h. F) (eq q q)" { apply refl_in >> { assumption | { rewrite [qb]; assumption } } }
    have t1 "typeof (Comb Id q) = Bool" { assumption }
    have t2 "typeof (Comb (Lam Bool (pick Bool)) q) = Bool" { assumption }
    have app "P (\h. F) (eq (Comb Id q) (Comb (Lam Bool (pick Bool)) q))" { apply comb_in >> { assumption | { apply eq_prop >> { assumption | { rewrite [t1, t2, reflexive] } | { rewrite [t1]; assumption } } } } }
    have a "P (\h. F) (eq q (Comb (Lam Bool (pick Bool)) q))" { apply trans_in "P" "\h. F" "q" "Comb Id q" >> assumption }
    apply trans_in "P" "\h. F" "q" "Comb (Lam Bool (pick Bool)) q" >> assumption }
  have a "P (\h. F) (eq True (pick Bool))" { apply all >> assumption }
  have b "P (\h. F) (eq p (pick Bool))" { apply all >> assumption }
  have pb "typeof p = Bool" { assumption }
  have kk "typeof (pick Bool) = Bool" { assumption }
  have c "P (\h. F) (eq (pick Bool) p)" { apply sym_in >> { assumption | { rewrite [pb, kk, reflexive] } | { rewrite [pb]; assumption } } }
  have d "P (\h. F) (eq True p)" { apply trans_in "P" "\h. F" "True" "pick Bool" >> assumption }
  apply eqmp_in "P" "\h. F" "True" >> { assumption | { apply true_in; assumption } }
qed

theorem cast_define_false: !P. plain P /\ cast_define_loose P ==> all_proved P
proof
  unfold [all_proved_def]; intro; unfold_at h3 [prop_def]
  have so "sorted Bool 0" { unfold [Bool_def, sorted_def]; simp }
  have al "!s. sorted s 0 ==> term (alike s) /\ typeof (alike s) = Bool"
  { intro; unfold [alike_def, pick_def, True_def, Id_def, eq_def, term_def, sorted_def, below_def, typeof_def, range_def, bounds_def, Bool_def]; simp; conjs >> assumption }
  have a0 "term (alike (Tyvar 0)) /\ typeof (alike (Tyvar 0)) = Bool" { apply al; unfold [sorted_def] }
  cases a0
  have c "term (Con 1 (alike (Tyvar 0)) Bool) /\ typeof (Con 1 (alike (Tyvar 0)) Bool) = Bool" { unfold [term_def, sorted_def, below_def, typeof_def]; conjs >> { assumption | rewrite [reflexive] } }
  cases c
  have pr "prop (eq (Con 1 (alike (Tyvar 0)) Bool) (alike (Tyvar 0)))" { apply eq_prop >> { assumption | { rewrite [h6, h8, reflexive] } | { rewrite [h8]; assumption } } }
  have nf "!x. ~free (alike (Tyvar 0)) x" { intro; intro; unfold_at h9 [alike_def, pick_def, True_def, Id_def, eq_def, Bool_def]; simp_at h9 [free_def, typeof_def]; absurd }
  have one "P (\h. F) (eq (Con 1 (alike (Tyvar 0)) (typeof (alike (Tyvar 0)))) (alike (Tyvar 0)))" { unfold_at h2 [cast_define_loose_def]; apply h2 >> { assumption | { rewrite [h6]; assumption } } }
  unfold_at one [h6]
  have at "!s. sorted s 0 ==> P (\h. F) (eq (Con 1 (alike (Tyvar 0)) Bool) (alike s))"
  { intro
    have z "P (\h. F) (retype (eq (Con 1 (alike (Tyvar 0)) Bool) (alike (Tyvar 0))) (\t. s))"
    { have pl "plain P" { assumption }; unfold_at pl [plain_def]
      have cast "!G H p m. P G p /\ (!h. G h ==> H (retype h m)) /\ (!n. sorted (m (Tyvar n)) 0) ==> P H (retype p m)" { assumption }
      apply cast "\h. F" >> { assumption | { intro; absurd } | { intro; assumption } } }
    have w "retype (eq (Con 1 (alike (Tyvar 0)) Bool) (alike (Tyvar 0))) (\t. s) = eq (Con 1 (alike (Tyvar 0)) Bool) (alike s)"
    { have w1 "retype (alike (Tyvar 0)) (\t. s) = alike s" { unfold [alike_def, pick_def, True_def, Id_def, eq_def, Bool_def]; simp [retype_def, typeof_def, range_def] }
      have w2 "retype Bool (\t. s) = Bool" { unfold [Bool_def]; simp [retype_def] }
      simp [eq_def, retype_def, typeof_def, w1, w2] }
    unfold_at z [w]; assumption }
  have ob "sorted One 0" { note ud up_down; cases ud; assumption }
  have x "P (\h. F) (eq (Con 1 (alike (Tyvar 0)) Bool) (alike One))" { apply at; assumption }
  have y "P (\h. F) (eq (Con 1 (alike (Tyvar 0)) Bool) (alike Bool))" { apply at; assumption }
  have t1 "term (alike One) /\ typeof (alike One) = Bool" { apply al; assumption }
  cases t1
  have tc "typeof (Con 1 (alike (Tyvar 0)) Bool) = Bool" { assumption }
  have to "typeof (alike One) = Bool" { assumption }
  have back "P (\h. F) (eq (alike One) (Con 1 (alike (Tyvar 0)) Bool))" { apply sym_in >> { assumption | { rewrite [tc, to, reflexive] } | { rewrite [tc]; assumption } } }
  have fine "P (\h. F) (alike One)" { note ao alike_one; have pl "plain P" { assumption }; unfold_at pl [plain_def]; have up "!G p. provable G p ==> P G p" { assumption }; apply up; assumption }
  have both "P (\h. F) (Con 1 (alike (Tyvar 0)) Bool)" { apply eqmp_in "P" "\h. F" "alike One" >> assumption }
  have wrong "P (\h. F) (alike Bool)" { apply eqmp_in "P" "\h. F" "Con 1 (alike (Tyvar 0)) Bool" >> assumption }
  apply alike_bool >> assumption
qed

theorem wrong_rules: !P. plain P /\ (inst_loose P \/ abs_loose P \/ cast_loose P \/ define_loose P \/ type_loose P \/ cast_define_loose P) ==> all_proved P
proof
  intro; cases h2 { apply inst_false >> assumption } { apply abs_false >> assumption } { apply cast_false >> assumption } { apply define_false >> assumption } { apply type_false >> assumption } { apply cast_define_false >> assumption }
qed
