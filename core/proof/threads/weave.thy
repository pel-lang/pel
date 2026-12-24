define homely (K:pool -> (num -> bool) -> (num -> num) -> bool) (P:mach -> bool) C u (out:num -> bool) gave = (out = blank /\ K C gave (memory u) /\ P u);

define guards (K:pool -> (num -> bool) -> (num -> num) -> bool) R W =
  ((!B gave m. K B gave m ==> covers (all_reads B) R /\ covers (all_writes B) W) /\
   (!B gave m g. K B gave m ==> (!x. ~W x ==> g x = m x) ==> K B gave g));

define weaves f act K R W s P = (guards K R W ==> !B gave. K B gave (memory s) ==> drives f act (polls f (resign act)) (homely K P) B s blank gave);

theorem blank_see: !B. may_see B blank = all_reads B /\ may_set B blank = all_writes B
proof
  intro; split
  { ext; rewrite [may_see_def]; split { intro; assumption } { intro; split { assumption } { intro; have no "~blank j" { apply blank_is }; absurd } } }
  { ext; rewrite [may_set_def]; split { intro; assumption } { intro; split { assumption } { intro; have no "~blank j" { apply blank_is }; absurd } } }
qed

theorem leave_w: !f act K R W s P. P s ==> weaves f act K R W s P
proof intro; unfold [weaves_def]; intro; apply drives_now; unfold [homely_def]; conjs { simp } { assumption } { assumption } qed

theorem weaves_code: !f act K R W s P. returns f R W s (\t. weaves f act K R W t P) ==> weaves f act K R W s P
proof
  intro; unfold [weaves_def]; intro; have g "guards K R W" { assumption }; unfold_at g [guards_def]; have gu "guards K R W" { assumption }
  have c "covers (all_reads B) R /\ covers (all_writes B) W" { have y "!B gave m. K B gave m ==> covers (all_reads B) R /\ covers (all_writes B) W" { assumption }; apply y "B" "gave" "memory s"; assumption }; cases c
  note bs blank_see "B"; cases bs; have b1 "may_see B blank = all_reads B" { assumption }; have b2 "may_set B blank = all_writes B" { assumption }
  apply drives_code; rewrite [b1, b2]
  have r "returns f (all_reads B) (all_writes B) s (\t. weaves f act K R W t P /\ !q. ~W q ==> memory t q = memory s q)" { apply more_rights "R" "W" >> assumption }
  apply returns_weaken "f" "all_reads B" "all_writes B" "s" "\t. weaves f act K R W t P /\ !q. ~W q ==> memory t q = memory s q" { intro; have w "weaves f act K R W t P" { assumption }; unfold_at w [weaves_def]; have z "guards K R W ==> !B gave. K B gave (memory t) ==> drives f act (polls f (resign act)) (homely K P) B t blank gave" { assumption }; apply z { assumption } { have y "!B gave m g. K B gave m ==> (!x. ~W x ==> g x = m x) ==> K B gave g" { assumption }; apply y "B" "gave" "memory s" >> assumption } } { assumption }
qed

theorem follow_w: !P f act K R W s Q. weaves f act K R W s P ==> (!t. P t ==> weaves f act K R W t Q) ==> weaves f act K R W s Q
proof
  intro; unfold_at h1 [weaves_def]; unfold [weaves_def]; intro
  apply drives_bind "f" "act" "polls f (resign act)" "homely K P" { apply h1 >> assumption }
  intro; have ho "homely K P B' u out gave'" { assumption }; unfold_at ho [homely_def]; have e "out = blank" { assumption }; rewrite [e]
  have w "weaves f act K R W u Q" { apply h2; assumption }; unfold_at w [weaves_def]; have y "guards K R W ==> !B gave. K B gave (memory u) ==> drives f act (polls f (resign act)) (homely K Q) B u blank gave" { assumption }; apply y >> assumption
qed

theorem pass_w: !P f act K R W s Q. returns f R W s P ==> (!t. P t ==> weaves f act K R W t Q) ==> weaves f act K R W s Q
proof intro; apply weaves_code; apply returns_weaken "f" "R" "W" "s" "P" { assumption } { assumption } qed

theorem enter_w: !i f act K R W r z c p h nf vf P. f p = i ==> weaves f act K R W (go i R W r z c p h nf vf) P ==> weaves f act K R W (Mach r z c p h nf vf) P
proof intro; apply weaves_code; apply enter "i" { assumption } { apply leave; assumption } qed
