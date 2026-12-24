
theorem prop_eq: !a b. prop (eq a b) ==> sorted a 2 /\ sorted b 2 /\ typeof b = typeof a /\ below a 0 /\ below b 0
proof
  intro; unfold_at h1 [prop_def, term_def, eq_def]; simp_at h1 [sorted_def, below_def, typeof_def, range_def, Bool_def]
  simp_at h2 [below_def]
  have e "typeof a = typeof b" { assumption }
  conjs >> { assumption | { rewrite [e] } }
qed

theorem eta_tree: !t f u. prop (eq (Lam t (Comb f (Bound 0 u))) f) ==> u = t
proof
  intro; have s "sorted (Lam t (Comb f (Bound 0 u))) 2 /\ sorted f 2 /\ typeof f = typeof (Lam t (Comb f (Bound 0 u))) /\ below (Lam t (Comb f (Bound 0 u))) 0 /\ below f 0" { apply prop_eq; assumption }
  cases s; clear h4; clear h1; simp_at h2 [sorted_def, bounds_def]; assumption
qed

theorem domain_arrow: !q r s. q = Arrow r s ==> domain q = r
proof intro; rewrite [h1]; simp [domain_def] qed

theorem con_same: !k j p. k = j ==> Comb (Con 0 (Prim 1) k) p = Comb (Con 0 (Prim 1) j) p
proof intro; rewrite [h1] qed

theorem select_tree: !p k. prop (Comb p (Comb (Con 0 (Prim 1) k) p)) ==> Comb (Con 0 (Prim 1) k) p = select p
proof
  intro; unfold_at h1 [prop_def, term_def]; cases h1
  have s "sorted (Comb p (Comb (Con 0 (Prim 1) k) p)) 2" { assumption }
  simp_at s [sorted_def, typeof_def]; unfold [select_def]
  have d "domain (typeof p) = range k" { apply domain_arrow "typeof p" "range k" "range (typeof p)"; assumption }
  apply con_same; rewrite [d]; assumption
qed

theorem zero_tree: !a k. prop (eq (Comb Suc a) (Con 0 (Prim 3) k)) ==> Con 0 (Prim 3) k = Zero
proof
  intro; have s "sorted (Comb Suc a) 2 /\ sorted (Con 0 (Prim 3) k) 2 /\ typeof (Con 0 (Prim 3) k) = typeof (Comb Suc a) /\ below (Comb Suc a) 0 /\ below (Con 0 (Prim 3) k) 0" { apply prop_eq; assumption }
  cases s; have t "typeof (Con 0 (Prim 3) k) = typeof (Comb Suc a)" { assumption }
  simp_at t [Suc_def, typeof_def, range_def]; unfold [Zero_def]; have ty "k = Ind" { assumption }; rewrite [ty]
qed
