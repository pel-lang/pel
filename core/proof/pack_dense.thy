theorem pack_dense: !base i k data q off out f R W v z c p m nf vf post.
  f p = Addi 3 3 64 ==> f (p + 4) = Cmp 3 4 ==>
  f (p + 8) = Ext (Bcond 0 off) ==>
  f (p + 12) = Wide (Wtwin 2 0 0 1 3 124) ==> f (p + 16) = Wide (Wtwin 2 0 2 3 3 126) ==>
  f (p + 20) = Branch out ==>
  p + 24 < WORD ==> WADD (p + 8) off = q ==> WADD (p + 20) out = q ==>
  v 3 = base + k ==> v 4 = base + i + 64 ==> base + i + 64 < WORD ==> k <= i ==>
  permits W (base + k) 64 ==>
  vget v 0 = vall (data 0) ==> vget v 1 = vall (data 1) ==>
  vget v 2 = vall (data 2) ==> vget v 3 = vall (data 3) ==>
  (!a b n d. k = i ==> returns f R W (Mach (UPDATE v 3 (base + k + 64)) a b q m n d) post) ==>
  (!a b n d. k < i ==> returns f R W (Mach (UPDATE v 3 (base + k + 64)) a b q (pack_store_pairs m (base + k) data) n d) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have output "WADD (base + k) 64 = base + k + 64" { apply wadd_small >> arith }
  have step "WADD p 4 = p + 4" { apply wadd_small >> arith }
  apply enter "Addi 3 3 64" { assumption }
  rewrite [go_def, h10, output, step]
  have left "UPDATE v 3 (base + k + 64) 3 = base + k + 64" { simp [UPDATE_def] }
  have right "UPDATE v 3 (base + k + 64) 4 = base + i + 64" { simp [UPDATE_def] }
  have compare "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  apply enter "Cmp 3 4" { assumption }
  rewrite [go_def, left, right, compare]
  have eq "!a b n d. aholds 0 a b n d = a" { intro; simp [aholds_def] }
  apply enter "Ext (Bcond 0 off)" { assumption }
  rewrite [go_def, ago_def, eq]
  cases "k = i"
  { have identity "(if base + k + 64 = base + i + 64 then WADD (p + 8) off else WADD (p + 8) 4) = q"
    { apply take_yes { arith } { assumption } }
    rewrite [identity]; apply h19; assumption }
  have copy "(if base + k + 64 = base + i + 64 then WADD (p + 8) off else WADD (p + 8) 4) = p + 12"
  { apply take_no { intro; arith } { apply wadd_small >> arith } }
  rewrite [copy]
  apply pack_write_pairs "base" "k" "data"
  { assumption }
  { have next "p + 12 + 4 = p + 16" { arith }; rewrite [next]; assumption }
  { arith } { assumption } { arith } { assumption }
  { simp [vget_upd] } { simp [vget_upd] } { simp [vget_upd] } { simp [vget_upd] }
  have last "p + 12 + 8 = p + 20" { arith }; rewrite [last]
  apply enter "Branch out" { assumption }
  rewrite [go_def, h9]; apply h20; arith
qed

theorem pack_dense_map: !base k data q out f R W v z c p m nf vf post.
  f p = Addi 3 3 64 ==>
  f (p + 4) = Wide (Wtwin 2 0 0 1 3 124) ==> f (p + 8) = Wide (Wtwin 2 0 2 3 3 126) ==>
  f (p + 12) = Branch out ==> WADD (p + 12) out = q ==> p + 16 < WORD ==>
  v 3 = base + k ==> base + k + 64 < WORD ==> permits W (base + k) 64 ==>
  vget v 0 = vall (data 0) ==> vget v 1 = vall (data 1) ==>
  vget v 2 = vall (data 2) ==> vget v 3 = vall (data 3) ==>
  returns f R W (Mach (UPDATE v 3 (base + k + 64)) z c q (pack_store_pairs m (base + k) data) nf vf) post ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have output "WADD (base + k) 64 = base + k + 64" { apply wadd_small >> arith }
  have step "WADD p 4 = p + 4" { apply wadd_small >> arith }
  apply enter "Addi 3 3 64" { assumption }
  rewrite [go_def, h7, output, step]
  apply pack_write_pairs "base" "k" "data"
  { assumption }
  { have next "p + 4 + 4 = p + 8" { arith }; rewrite [next]; assumption }
  { arith } { simp [UPDATE_def] } { assumption } { assumption }
  { simp [vget_upd] } { simp [vget_upd] } { simp [vget_upd] } { simp [vget_upd] }
  have last "p + 4 + 8 = p + 12" { arith }; rewrite [last]
  apply enter "Branch out" { assumption }
  rewrite [go_def, h5]; assumption
qed
