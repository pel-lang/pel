define typed_map (m:hol -> hol) = (!n t. sorted t 0 ==> term (m (Free n t)) /\ typeof (m (Free n t)) = t);

define plain (P:(hol -> bool) -> hol -> bool) =
  ((!G p. provable G p ==> P G p) /\
  (!G a b c. P G (eq a b) /\ P G (eq b c) ==> P G (eq a c)) /\
  (!G f g a b. P G (eq f g) /\ P G (eq a b) /\ prop (eq (Comb f a) (Comb g b)) ==> P G (eq (Comb f a) (Comb g b))) /\
  (!G p q. P G (eq p q) /\ P G p ==> P G q) /\
  (!G p q. P (\h. G h \/ h = q) p /\ P (\h. G h \/ h = p) q ==> P G (eq p q)) /\
  (!G H p m. P G p /\ (!h. G h ==> H (inst h m)) /\ (!n t. sorted t 0 ==> term (m (Free n t)) /\ typeof (m (Free n t)) = t) ==> P H (inst p m)));

define all_proved (P:(hol -> bool) -> hol -> bool) = (!p. prop p ==> P (\h. F) p);

define inst_loose (P:(hol -> bool) -> hol -> bool) =
  (!G H p m. P G p /\ (!h. G h ==> H (inst h m)) ==> P H (inst p m));

define abs_loose (P:(hol -> bool) -> hol -> bool) =
  (!G n t a b. P G (eq a b) /\ sorted t 0 ==> P G (eq (Lam t (bind a (Free n t) 0)) (Lam t (bind b (Free n t) 0))));

define cast_loose (P:(hol -> bool) -> hol -> bool) =
  (!G p m. P G p /\ (!n. sorted (m (Tyvar n)) 0) ==> P G (retype p m));

define define_loose (P:(hol -> bool) -> hol -> bool) =
  (!G t. prop (eq (Con 1 t (typeof t)) t) ==> P G (eq (Con 1 t (typeof t)) t));

define Id = Lam Bool (Bound 0 Bool);

define True = eq Id Id;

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

theorem ours_plain: plain provable
proof
  unfold [plain_def]; conjs { intro; assumption } { intro; apply provable_rule4 "G" "a" "b" "c" >> assumption } { intro; apply provable_rule5 >> assumption }
    { intro; apply provable_rule8 "G" "p" >> assumption } { intro; apply provable_rule9 >> assumption } { intro; apply provable_rule10 "G" >> assumption }
qed

theorem wrong_rules: !P. plain P /\ (inst_loose P \/ abs_loose P \/ cast_loose P \/ define_loose P) ==> all_proved P
proof
  intro; cases h2 { apply inst_false >> assumption } { apply abs_false >> assumption } { apply cast_false >> assumption } { apply define_false >> assumption }
qed
