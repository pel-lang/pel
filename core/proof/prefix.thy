inductive partitioned:
  (!(edge:num -> num -> bool). partitioned edge 0) /\
  (!edge i k. partitioned edge i ==> edge i k ==> partitioned edge k);

define readable_slice R (W:num -> bool) r h = ordinary r h /\ permits R r;

define prefix_law relation (r:num -> num) (h:num -> num) answer after =
  after = h /\ answer <= r 1 /\ partitioned (relation r h) answer /\
  (!k. relation r h answer k ==> F);

define prefix_policy relation image =
  conforms readable_slice (promises (prefix_law relation)) image;

theorem partition_rule: !seed edge inv relation.
  (!i a. seed i a ==> i = 0) ==>
  (!i a k b. entails (edge i a k b) (relation i k)) ==>
  !i a. tracked seed edge inv i a ==> partitioned relation i
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  apply visit_rule "seed" "edge" "inv" "\i a. partitioned relation i"
  { intro; have zero "i = 0" { apply h1 "i" "a"; assumption }
    rewrite [zero]; apply partitioned_rule1 }
  { intro; apply partitioned_rule2 "relation" "i" { assumption }
    unfold_at h2 [entails_def]
    apply h2 "i" "a" "k" "b"; assumption }
qed

theorem prefix_halt: !relation r h t i n.
  partitioned (relation r h) i ==> n = i ==> i <= r 1 ==>
  (!k. relation r h i k ==> F) ==>
  entails (observed t r n h) (promises (prefix_law relation) r h t)
proof
  intro; apply on_return; unfold [prefix_law_def]; rewrite [h2]
  conjs >> { assumption | simp }
qed

theorem exclude_alternatives: !p q.
  (p ==> F) ==> (q ==> F) ==> ((p \/ q) ==> F)
proof intro; cases h3 { apply h1; assumption } { apply h2; assumption } qed
