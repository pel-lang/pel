theorem cs_beq: !p1 pt f p k r z c A Q. f p = Ext (Bcond 0 k) ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (z ==> tri f (cst pt r z c A) Q) ==> (~z ==> tri f (cst p1 r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "z:bool"
  { have zz "z:bool" { assumption }
    apply cst_go "f" "p" "Ext (Bcond 0 k)" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; simp [go_def, ago_def, h3, zz] } | { apply h4; assumption } } }
  { have zz "~(z:bool)" { assumption }
    apply cst_go "f" "p" "Ext (Bcond 0 k)" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; simp [go_def, ago_def, h2, zz] } | { apply h5; assumption } } }
qed
