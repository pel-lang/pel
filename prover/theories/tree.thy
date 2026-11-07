theorem ext_eq: !(f:'a -> 'b) g. (!x. f x = g x) ==> f = g
proof intro; ext; use h1 "x"; assumption qed

theorem fun_eq: !(f:'a -> 'b) g. f = g <=> (!x. f x = g x)
proof intro; split { intro; simp } { intro; apply ext_eq; assumption } qed

define MK_PAIR (x:'a) (y:'b) = \a b. a = x /\ b = y;

define IS_PAIR (p:'a -> 'b -> bool) = ?x y. p = MK_PAIR x y;

theorem is_pair_mk: !(x:'a) (y:'b). IS_PAIR (MK_PAIR x y)
proof intro; unfold [IS_PAIR_def]; exists "x" "y"; simp qed

theorem is_pair_witness: IS_PAIR (MK_PAIR (@x:'a. T) (@y:'b. T))
proof apply is_pair_mk qed

typedef prod abs_prod rep_prod is_pair_witness;

define , (x:'a) (y:'b) = abs_prod (MK_PAIR x y);

define FST (p:'a # 'b) = @x. ?y. p = x, y;
define SND (p:'a # 'b) = @y. ?x. p = x, y;

theorem rep_pair: !(x:'a) (y:'b). rep_prod (x, y) = MK_PAIR x y
proof
  intro; unfold [pair_def]
  use prod_rep_abs "MK_PAIR (x:'a) (y:'b)"
  use is_pair_mk "x" "y"
  by [h1, h2]
qed

theorem mk_pair_inj: !(x:'a) (y:'b) a b. MK_PAIR x y = MK_PAIR a b ==> x = a /\ y = b
proof
  intro
  simp_at h1 [MK_PAIR_def, fun_eq]
  use h1 "x" "y"
  simp_at h2
  split { assumption } { assumption }
qed

theorem pair_inj [simp]: !(x:'a) (y:'b) a b. x, y = a, b <=> x = a /\ y = b
proof
  intro; split
  { intro
    apply mk_pair_inj
    use rep_pair "x" "y"; use rep_pair "a" "b"
    by [h1, h2, h3] }
  { intro; simp }
qed

theorem fst_pair [simp]: !(x:'a) (y:'b). FST (x, y) = x
proof intro; simp [FST_def, select_eq2] qed

theorem snd_pair [simp]: !(x:'a) (y:'b). SND (x, y) = y
proof intro; simp [SND_def, select_eq2] qed

define CONS_PATH (k:num) (q:num -> num) = \n. if n = 0 then k else q (@m. n = SUC m);

theorem cons_zero [simp]: !k q. CONS_PATH k q 0 = k
proof intro; simp [CONS_PATH_def] qed

theorem cons_suc [simp]: !k q n. CONS_PATH k q (SUC n) = q n
proof intro; simp [CONS_PATH_def, select_eq2] qed

theorem cons_eta: !k q. (\n. CONS_PATH k q (SUC n)) = q
proof intro; ext; simp qed

define RAW_LEAF = \(p:num -> num). (0, @(l:'l). T);

define RAW_NODE (l:'l) (f:num -> (num -> num) -> num # 'l) =
  \p. if p 0 = 0 then (1, l) else f (@m. p 0 = SUC m) (\n. p (SUC n));

theorem raw_distinct: !(l:'l) f. ~(RAW_NODE l f = RAW_LEAF)
proof
  intro
  simp_at h1 [RAW_LEAF_def, RAW_NODE_def, fun_eq]
  use h1 "\(n:num). 0"
  simp_at h2
qed

theorem raw_node_at: !(l:'l) f k q. RAW_NODE l f (CONS_PATH (SUC k) q) = f k q
proof intro; unfold [RAW_NODE_def]; simp [select_eq2, cons_eta] qed

theorem raw_node_label: !(l:'l) f q. RAW_NODE l f (CONS_PATH 0 q) = (1, l)
proof intro; unfold [RAW_NODE_def]; simp qed

theorem raw_inj: !(l:'l) f m g. RAW_NODE l f = RAW_NODE m g ==> l = m /\ f = g
proof
  intro
  have "!q. RAW_NODE (l:'l) f q = RAW_NODE m g q" { intro; rewrite [h1]; simp }
  split
  { use h2 "CONS_PATH 0 (\(n:num). 0)"; unfold_at h3 [raw_node_label]; simp_at h3; assumption }
  { ext; ext; use h2 "CONS_PATH (SUC x) x'"; unfold_at h3 [raw_node_at]; assumption }
qed

define IS_TREE (t:(num -> num) -> num # 'l) =
  !P. P RAW_LEAF /\ (!l f. (!n. P (f n)) ==> P (RAW_NODE l f)) ==> P t;

theorem is_tree_leaf: IS_TREE (RAW_LEAF:(num -> num) -> num # 'l)
proof unfold [IS_TREE_def]; intro; assumption qed

theorem is_tree_node: !(l:'l) f. (!n. IS_TREE (f n)) ==> IS_TREE (RAW_NODE l f)
proof
  intro; unfold [IS_TREE_def]; intro
  apply h3; intro
  use h1 "n"
  unfold_at h4 [IS_TREE_def]
  apply h4 >> assumption
qed

typedef tree abs_tree rep_tree is_tree_leaf;

define Leaf = abs_tree (RAW_LEAF:(num -> num) -> num # 'l);
define Node (l:'l) f = abs_tree (RAW_NODE l (\n. rep_tree (f n)));

theorem is_tree_rep: !(t:'l tree). IS_TREE (rep_tree t)
proof intro; rewrite [tree_rep_abs]; simp [tree_abs_rep] qed

theorem rep_leaf: rep_tree (Leaf:'l tree) = RAW_LEAF
proof
  unfold [Leaf_def]
  use tree_rep_abs "RAW_LEAF:(num -> num) -> num # 'l"
  use is_tree_leaf
  by [h1, is_tree_leaf]
qed

theorem rep_node: !(l:'l) f. rep_tree (Node l f) = RAW_NODE l (\n. rep_tree (f n))
proof
  intro; unfold [Node_def]
  use tree_rep_abs "RAW_NODE (l:'l) (\n. rep_tree (f n))"
  use is_tree_node "l" "\n. rep_tree ((f:num -> 'l tree) n)"
  have "!n. IS_TREE (rep_tree ((f:num -> 'l tree) n))" { intro; apply is_tree_rep }
  use h2
  by [h1, h4]
qed

theorem leaf_node [simp]: !(l:'l) f. ~(Leaf = Node l f)
proof
  intro
  have "rep_tree (Node (l:'l) f) = rep_tree Leaf" { rewrite [h1]; simp }
  unfold_at h2 [rep_node, rep_leaf]
  use raw_distinct "l" "\n. rep_tree ((f:num -> 'l tree) n)"
  absurd
qed

theorem rep_tree_inj: !(s:'l tree) t. rep_tree s = rep_tree t ==> s = t
proof
  intro
  use tree_abs_rep "s"; use tree_abs_rep "t"
  by [h1, h2, h3]
qed

theorem node_inj [simp]: !(l:'l) f m g. Node l f = Node m g <=> l = m /\ f = g
proof
  intro; split
  { intro
    have "rep_tree (Node (l:'l) f) = rep_tree (Node m g)" { rewrite [h1]; simp }
    unfold_at h2 [rep_node]
    use raw_inj "l" "\n. rep_tree ((f:num -> 'l tree) n)" "m" "\n. rep_tree ((g:num -> 'l tree) n)"
    split
    { assumption }
    { ext; apply rep_tree_inj; simp_at h4 [fun_eq]; ext; use h4 "x" "x'"; assumption } }
  { intro; simp }
qed

theorem tree_induct: !P. P (Leaf:'l tree) ==> (!l f. (!n. P (f n)) ==> P (Node l f)) ==> !t. P t
proof
  intro
  use is_tree_rep "t"
  unfold_at h3 [IS_TREE_def]
  use h3 "\r. IS_TREE r /\ P (abs_tree r)"
  obtain "IS_TREE (rep_tree t) /\ P (abs_tree (rep_tree (t:'l tree)))"
    { apply h4
      { apply is_tree_leaf }
      { use h1; unfold_at h1 [Leaf_def]; assumption }
      { intro; conjs
        { apply is_tree_node; intro; use h5 "n"; assumption }
        { use h2 "l" "\n. abs_tree ((f:num -> (num -> num) -> num # 'l) n)"
          have "!n. P (abs_tree ((f:num -> (num -> num) -> num # 'l) n))" { intro; use h5 "n"; assumption }
          use h6
          have "(\n. rep_tree (abs_tree ((f:num -> (num -> num) -> num # 'l) n))) = f"
            { ext; use h5 "x"; use tree_rep_abs "(f:num -> (num -> num) -> num # 'l) x"; by [h9, h11] }
          simp_at h8 [Node_def, h9]; assumption } } }
  simp_at h6 [tree_abs_rep]
  assumption
qed

define TREE_GRAPH (e:'r) (h:'l -> (num -> 'l tree) -> (num -> 'r) -> 'r) t y =
  !R. R Leaf e /\ (!l f r. (!n. R (f n) (r n)) ==> R (Node l f) (h l f r)) ==> R t y;

theorem tree_graph_leaf: !(e:'r) (h:'l -> (num -> 'l tree) -> (num -> 'r) -> 'r). TREE_GRAPH e h Leaf e
proof intro; unfold [TREE_GRAPH_def]; intro; assumption qed

theorem tree_graph_node: !(e:'r) (h:'l -> (num -> 'l tree) -> (num -> 'r) -> 'r) l f r.
  (!n. TREE_GRAPH e h (f n) (r n)) ==> TREE_GRAPH e h (Node l f) (h l f r)
proof
  intro; unfold [TREE_GRAPH_def]; intro
  apply h3; intro
  use h1 "n"
  unfold_at h4 [TREE_GRAPH_def]
  apply h4 >> assumption
qed

theorem tree_graph_cases: !(e:'r) (h:'l -> (num -> 'l tree) -> (num -> 'r) -> 'r) t y.
  TREE_GRAPH e h t y ==>
  TREE_GRAPH e h t y /\ (t = Leaf ==> y = e) /\
  (!l f. t = Node l f ==> ?r. (!n. TREE_GRAPH e h (f n) (r n)) /\ y = h l f r)
proof
  intro
  unfold_at h1 [TREE_GRAPH_def]
  use h1 "\t y. TREE_GRAPH e h t y /\ (t = Leaf ==> y = e) /\ (!l f. t = Node l f ==> ?r. (!n. TREE_GRAPH e h (f n) (r n)) /\ y = h l f r)"
  apply h2
  { apply tree_graph_leaf }
  { simp }
  { simp }
  { intro
    have "!n. TREE_GRAPH e h ((f:num -> 'l tree) n) (r n)" { intro; use h3 "n"; assumption }
    conjs
    { apply tree_graph_node; assumption }
    { simp }
    { intro; simp_at h5; exists "r"; split
      { intro; use h4 "n"; simp_at h7; assumption }
      { simp } } }
qed

theorem tree_graph_unique: !(e:'r) (h:'l -> (num -> 'l tree) -> (num -> 'r) -> 'r) t.
  ?y. TREE_GRAPH e h t y /\ !z. TREE_GRAPH e h t z ==> z = y
proof
  intro; gen "t"; apply tree_induct
  { exists "e"; split
    { apply tree_graph_leaf }
    { intro; use tree_graph_cases "e" "h" "Leaf:'l tree" "z"; apply h2; simp } }
  { intro
    have "!n. TREE_GRAPH e h ((f:num -> 'l tree) n) (@y. TREE_GRAPH e h (f n) y)"
      { intro; use h1 "n"; use select_ax "\y. TREE_GRAPH e h ((f:num -> 'l tree) n) y" "y"; assumption }
    exists "h (l:'l) f (\n. @y. TREE_GRAPH e h (f n) y)"
    split
    { apply tree_graph_node; intro; use h2 "n"; assumption }
    { intro
      use tree_graph_cases "e" "h" "Node (l:'l) f" "z"
      use h5 "l" "f"
      have "r = (\n. @y. TREE_GRAPH e h ((f:num -> 'l tree) n) y)"
        { ext; use h1 "x"; use h6 "x"; use h2 "x"
          use h9 "r x"
          use h9 "@y. TREE_GRAPH e h ((f:num -> 'l tree) x) y"
          by [h12, h13] }
      rewrite [h7]; rewrite [h8] } }
qed

theorem tree_rec: !(e:'r) (h:'l -> (num -> 'l tree) -> (num -> 'r) -> 'r).
  ?g. g Leaf = e /\ !l f. g (Node l f) = h l f (\n. g (f n))
proof
  intro
  have "!t. TREE_GRAPH e h (t:'l tree) (@y. TREE_GRAPH e h t y)"
    { intro; use tree_graph_unique "e" "h" "t"
      use select_ax "\y. TREE_GRAPH e h (t:'l tree) y" "y"; assumption }
  exists "\t. @y. TREE_GRAPH e h (t:'l tree) y"
  split
  { use h1 "Leaf:'l tree"
    use tree_graph_cases "e" "h" "Leaf:'l tree" "@y. TREE_GRAPH e h (Leaf:'l tree) y"
    apply h3; simp }
  { intro
    use h1 "Node (l:'l) f"
    use tree_graph_node "e" "h" "l" "f" "\n. @y. TREE_GRAPH e h ((f:num -> 'l tree) n) y"
    have "TREE_GRAPH e h (Node (l:'l) f) (h l f (\n. @y. TREE_GRAPH e h (f n) y))"
      { apply h3; intro; use h1 "(f:num -> 'l tree) n"; assumption }
    use tree_graph_unique "e" "h" "Node (l:'l) f"
    use h6 "@y. TREE_GRAPH e h (Node (l:'l) f) y"
    use h6 "h (l:'l) f (\n. @y. TREE_GRAPH e h (f n) y)"
    by [h7, h8] }
qed

define LABEL_OF t = @(l:'l). ?f. t = Node l f;
define KID (t:'l tree) = @f. ?l. t = Node l f;

theorem label_of [simp]: !(l:'l) f. LABEL_OF (Node l f) = l
proof intro; simp [LABEL_OF_def, select_eq2] qed

theorem kid [simp]: !(l:'l) f. KID (Node l f) = f
proof intro; simp [KID_def, select_eq2] qed
