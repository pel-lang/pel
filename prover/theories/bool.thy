theorem imp_cong: !p p' q q'. (p <=> p') ==> (p' ==> (q <=> q')) ==> ((p ==> q) <=> (p' ==> q'))
proof intro >> taut qed

theorem not_not [simp]: !p. ~~p <=> p
proof intro; taut qed

theorem nnf_not_not: !p. ~~p <=> p
proof intro; taut qed

theorem nnf_imp: !p q. (p ==> q) <=> ~p \/ q
proof intro; taut qed

theorem nnf_iff: !p q. (p <=> q) <=> (p \/ ~q) /\ (~p \/ q)
proof intro; taut qed

theorem nnf_not_and: !p q. ~(p /\ q) <=> ~p \/ ~q
proof intro; taut qed

theorem nnf_not_or: !p q. ~(p \/ q) <=> ~p /\ ~q
proof intro; taut qed

theorem nnf_or_and: !p q r. p \/ (q /\ r) <=> (p \/ q) /\ (p \/ r)
proof intro; taut qed

theorem nnf_and_or: !p q r. (q /\ r) \/ p <=> (q \/ p) /\ (r \/ p)
proof intro; taut qed

theorem nnf_not_all: !P. ~(!(x:'a). P x) <=> (?x. ~P x)
proof
  intro; split
  { intro; contradiction; have "!(x:'a). P x"
      { intro; contradiction; have "?(x:'a). ~P x" { exists "x"; assumption } absurd }
    absurd }
  { intro; use h2 "x"; absurd }
qed

theorem nnf_not_ex: !P. ~(?(x:'a). P x) <=> (!x. ~P x)
proof
  intro; split
  { intro; have "?(x:'a). P x" { exists "x"; assumption } absurd }
  { intro; use h1 "x"; absurd }
qed

theorem nnf_or_all: !p Q. p \/ (!(x:'a). Q x) <=> (!x. p \/ Q x)
proof
  intro; split
  { intro; cases h1 { left; assumption } { right; use h1 "x"; assumption } }
  { intro; cases "p" { left; assumption }
    { right; intro; use h1 "x"; cases h3 { absurd } { assumption } } }
qed

theorem nnf_all_or: !p Q. (!(x:'a). Q x) \/ p <=> (!x. Q x \/ p)
proof
  intro; split
  { intro; cases h1 { left; use h1 "x"; assumption } { right; assumption } }
  { intro; cases "p" { right; assumption }
    { left; intro; use h1 "x"; cases h3 { assumption } { absurd } } }
qed

theorem nnf_or_ex: !p Q. p \/ (?(x:'a). Q x) <=> (?x. p \/ Q x)
proof
  intro; split
  { intro; cases h1 { exists "(x:'a)"; left; assumption } { exists "x"; right; assumption } }
  { intro; cases h1 { left; assumption } { right; exists "x"; assumption } }
qed

theorem nnf_ex_or: !p Q. (?(x:'a). Q x) \/ p <=> (?x. Q x \/ p)
proof
  intro; split
  { intro; cases h1 { exists "x"; left; assumption } { exists "(x:'a)"; right; assumption } }
  { intro; cases h1 { left; exists "x"; assumption } { right; assumption } }
qed
