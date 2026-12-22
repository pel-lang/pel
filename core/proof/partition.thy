theorem partition_rule: !seed edge inv relation.
  (!i a m. seed i a m ==> i = 0) ==>
  (!i a m k b n. entails (edge i a m k b n) (relation i k)) ==>
  !i a m. tracked seed edge inv i a m ==> partitioned relation i
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  apply visit_rule "seed" "edge" "inv" "\i a m. partitioned relation i"
  { intro; have zero "i = 0" { apply h1 "i" "a" "m"; assumption }
    rewrite [zero]; apply partitioned_rule1 }
  { intro; apply partitioned_rule2 "relation" "i" { assumption }
    unfold_at h2 [entails_def]
    apply h2 "i" "a" "m" "k" "b" "n"; assumption }
qed

theorem prefix_halt: !relation r h t i n.
  partitioned (relation r h) i ==> n = i ==> i <= r 1 ==>
  (!k. relation r h i k ==> F) ==>
  entails (observed t 16 r n h) (promises 16 (prefix_law relation) r h t)
proof
  intro; apply on_return; unfold [prefix_law_def]; rewrite [h2]
  conjs >> { assumption | simp }
qed

theorem exclude_alternatives: !p q.
  (p ==> F) ==> (q ==> F) ==> ((p \/ q) ==> F)
proof intro; cases h3 { apply h1; assumption } { apply h2; assumption } qed
