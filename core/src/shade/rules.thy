theorem shade_typed: !n m. (!i. m i < 256) ==> n < WORD ==> ordinary nowhere n m
proof
  intro; unfold [ordinary_def, nowhere_def]; split { arith } { intro; apply h1 }
qed
theorem shade_all: !(P:num -> bool) c. c = (@x. ~P x) ==> P c ==> !x. P x
proof
  intro; unfold_at h2 [h1]
  cases "P x"
  { assumption }
  { use select_ax "\x. ~P x" "x"; absurd }
qed
theorem shade_bytes_all: !(P:(num -> num) -> bool) c. c = (@x. ~P x) ==> P c ==> !x. P x
proof
  intro; unfold_at h2 [h1]
  cases "P x"
  { assumption }
  { use select_ax "\x. ~P x" "x"; absurd }
qed
theorem shade_weaker: !inner given granted wanted image. conforms inner given image ==>
  (!R W r h. granted R W r h ==> inner R W r h) ==> (!r h t. given r h t ==> wanted r h t) ==>
  conforms granted wanted image
proof
  intro; unfold_at h1 [conforms_def]; unfold [conforms_def]; intro
  obtain "?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\ runs R W (Mach r z c p h nf vf) t /\ given r h t"
  { apply h1 >> { assumption | { apply h2; assumption } } }
  exists "t"; conjs >> { assumption | { apply h3; assumption } }
qed
