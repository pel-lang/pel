define frame_in inputs frame out stop image =
  !R W r z c p h a b sp.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> untouched W p (p + extent image) ==>
    r 31 = sp + frame ==> MOD sp 16 = 0 ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==>
    permits W sp frame ==> r 30 < WORD ==> (!i. i < inputs ==> r i < WORD) ==>
    at_state R W (Mach r z c p h a b)
      (\t. ?u m. t = Mach u z c (p + stop) m a b /\ u 31 = sp /\ framed (byte_in sp frame) h m /\
        load 8 m (sp + out) = r 30 /\ (!i. i < inputs ==> load 8 m (sp + out + 24 + i * 8) = r i));

define frame_call inputs frame out start dest resume image =
  !R W r z c p h a b sp.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> untouched W p (p + extent image) ==>
    r 31 = sp ==> MOD sp 16 = 0 ==> sp + frame < WORD ==> permits R sp frame ==>
    at_state R W (Mach r z c (p + start) h a b)
      (\t. ?u. t = Mach u z c (p + dest) h a b /\ u 31 = sp /\ u 30 = p + resume /\
        (!i. i < inputs ==> u i = load 8 h (sp + out + 24 + i * 8)));

define frame_result both frame out start stop image =
  !R W r z c p h a b sp.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> untouched W p (p + extent image) ==>
    r 31 = sp ==> MOD sp 16 = 0 ==> sp + frame < WORD ==> permits W sp frame ==>
    r 0 < WORD ==> (both ==> r 1 < WORD) ==>
    at_state R W (Mach r z c (p + start) h a b)
      (\t. ?m. t = Mach r z c (p + stop) m a b /\ framed (byte_in (sp + out + 8) 16) h m /\
        load 8 m (sp + out + 8) = (if both then r 1 else r 0) /\
        (both ==> load 8 m (sp + out + 16) = r 0));

define frame_return both frame out start image =
  !R W r z c p h a b sp.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> untouched W p (p + extent image) ==>
    r 31 = sp ==> MOD sp 16 = 0 ==> MOD (sp + frame) 16 = 0 ==> sp + frame < WORD ==> permits R sp frame ==>
    load 8 h (sp + out) < WORD ==>
    at_state R W (Mach r z c (p + start) h a b)
      (\t. ?u. t = Mach u z c (load 8 h (sp + out)) h a b /\ u 31 = sp + frame /\
        u 30 = load 8 h (sp + out) /\ u (if both then 1 else 0) = load 8 h (sp + out + 8) /\
        (both ==> u 0 = load 8 h (sp + out + 16)));

theorem frame_site: !k span move image p R W r z c pc h a b Q.
  site_at k (stack_block span move) image ==> aligned k ==> pc = p + k ==>
  aligned p ==> loaded image h p ==> p + extent image < WORD ==> untouched W p (p + extent image) ==>
  MOD (r 31) 16 = 0 ==> r 31 < WORD ==>
  move R W r pc h (\u q m. Q (Mach u z c q m a b)) ==>
  at_state R W (Mach r z c pc h a b) Q
proof
  intro; unfold_at h1 [site_at_def]; unfold_at h1 [stack_block_def]
  have aligned_pc "aligned pc"
  { rewrite [h3]; unfold_at h2 [aligned_def]; unfold_at h4 [aligned_def]
    unfold [aligned_def]; exists "k'' + k'"; arith }
  have code "loaded piece h pc" { rewrite [h3]; apply h12; assumption }
  have lo "p <= pc" { arith }
  have hi "pc + span <= p + extent image" { arith }
  use h14 "p" "extent image" "R" "W" "r" "z" "c" "pc" "h" "a" "b" "\u q m. Q (Mach u z c q m a b)"
  unfold_at h15 [at_state_def]; unfold [at_state_def]
  exists "t"; split { assumption }; rewrite [h16]; assumption
qed

theorem frame_slot: !frame R sp i.
  permits R sp frame ==> i + 8 <= frame ==> permits R (sp + i) 8
proof
  intro; unfold [permits_def]; intro; rewrite [add_assoc]
  unfold_at h1 [permits_def]; apply h1; arith
qed

theorem frame_roundtrip: !m s v.
  v < WORD ==> load 8 (store 8 m s v) s = v
proof
  intro; apply packed_roundtrip; rewrite [octet_limit_word]; assumption
qed

theorem frame_preserve: !m x y v.
  x + 8 <= y ==> load 8 (store 8 m y v) x = load 8 m x
proof
  intro; apply load_same; intro; apply store_outside; left; arith
qed

define frame_saved inputs frame out sp (r:num -> num) h m =
  framed (byte_in sp frame) h m /\ load 8 m (sp + out) = r 30 /\
  (!i. i < inputs ==> load 8 m (sp + out + 24 + i * 8) = r i);

theorem frame_saved_link: !frame out sp (r:num -> num) h.
  out + 8 <= frame ==> r 30 < WORD ==>
  frame_saved 0 frame out sp r h (store 8 h (sp + out) (r 30))
proof
  intro; unfold [frame_saved_def]; conjs
  { apply frame_packed { intro; unfold [byte_in_def]; split >> arith } { apply frame_empty } }
  { apply frame_roundtrip; assumption }
  { intro; arith }
qed

theorem frame_saved_next: !i j slot frame out sp r h m.
  j = i + 1 ==> slot = out + 24 + i * 8 ==> slot + 8 <= frame ==> r i < WORD ==>
  frame_saved i frame out sp r h m ==>
  frame_saved j frame out sp r h (store 8 m (sp + slot) (r i))
proof
  intro; unfold_at h5 [frame_saved_def]; unfold [frame_saved_def]; conjs
  { apply frame_packed { intro; unfold [byte_in_def]; split >> arith } { assumption } }
  { have keep "load 8 (store 8 m (sp + slot) (r i)) (sp + out) = load 8 m (sp + out)"
    { apply frame_preserve; arith }
    rewrite [keep]; assumption }
  intro; cases "i' = i"
  { have here "sp + out + 24 + i' * 8 = sp + slot" { arith }
    rewrite [here]; rewrite [h9]; apply frame_roundtrip; assumption }
  have keep "load 8 (store 8 m (sp + slot) (r i)) (sp + out + 24 + i' * 8) = load 8 m (sp + out + 24 + i' * 8)"
  { apply frame_preserve; arith }
  rewrite [keep]; apply h7; arith
qed

define frame_saves i inputs out move =
  !frame sp (R:num -> bool) W (r:num -> num) p h m (P:(num -> num) -> num -> (num -> num) -> bool).
    r 31 = sp ==> MOD sp 16 = 0 ==> sp + frame < WORD ==> permits W sp frame ==>
    out + 24 + inputs * 8 <= frame ==> (!j. j < inputs ==> r j < WORD) ==>
    frame_saved i frame out sp r h m ==>
    (!u. frame_saved inputs frame out sp r h u ==> P r (p + 8 + inputs * 4) u) ==>
    move R W r (p + 8 + i * 4) m P;

theorem frame_saves_end: !inputs out. frame_saves inputs inputs out stack_next
proof
  unfold [frame_saves_def, stack_next_def]; intro; apply h8; assumption
qed

theorem frame_saves_step: !j i inputs out slot move.
  j = i + 1 ==> i < inputs ==> slot = out + 24 + i * 8 ==>
  frame_saves j inputs out move ==>
  frame_saves i inputs out (stack_store i slot move)
proof
  intro; unfold_at h4 [frame_saves_def]; unfold [frame_saves_def]; intro
  unfold [stack_store_def]; rewrite [h5]; conjs
  { assumption } { arith } { apply frame_slot "frame" >> { assumption | arith } }
  have pc "p + 8 + i * 4 + 4 = p + 8 + j * 4" { arith }
  rewrite [pc]
  apply h4 "frame" "sp" "R" "W" "r" "p" "h" >> { assumption | { apply frame_saved_next "i" >> { assumption | arith | { apply h10; assumption } } } }
qed

theorem frame_in_intro: !move inputs frame out stop image.
  inputs <= 12 ==> out + 24 + inputs * 8 <= frame ==> stop = 8 + inputs * 4 ==>
  frame_saves 0 inputs out move ==>
  site_at 0 (stack_block stop (stack_sub frame (stack_store 30 out move))) image ==>
  frame_in inputs frame out stop image
proof
  intro; unfold_at h4 [frame_saves_def]; unfold [frame_in_def]; intro
  apply frame_site "0" "stop" "stack_sub frame (stack_store 30 out move)" "image" "p"
  { assumption } { unfold [aligned_def]; exists "0"; arith } { arith }
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  have sub "DIFF (r 31) frame = sp" { apply arith_diff; arith }
  have top "UPDATE r 31 sp 31 = sp" { simp [UPDATE_def] }
  have link "UPDATE r 31 sp 30 = r 30" { simp [UPDATE_def] }
  have keep "!j. j < inputs ==> UPDATE r 31 sp j = r j"
  { intro; have neq "~(j = 31)" { arith }; simp [UPDATE_def, neq] }
  unfold [stack_sub_def, stack_store_def]; rewrite [sub, top]; conjs
  { arith } { assumption } { assumption } { assumption } { arith }
  { apply frame_slot "frame" >> { assumption | arith } }
  have pc "p + 4 + 4 = p + 8 + 0 * 4" { arith }
  rewrite [pc]
  apply h4 "frame" "sp" "R" "W" "UPDATE r 31 sp" "p" "h"
  { assumption } { assumption } { arith } { assumption } { assumption }
  { intro; use keep "j"; rewrite [h18]; apply h16; assumption }
  { apply frame_saved_link { arith } { rewrite [link]; assumption } }
  intro; unfold_at h17 [frame_saved_def]
  exists "UPDATE r 31 sp" "u"
  have done "p + 8 + inputs * 4 = p + stop" { arith }
  conjs { rewrite [done] } { assumption } { assumption }
  { rewrite [h18, link] }
  intro; use keep "i"; use h19 "i"; rewrite [h22, h21]
qed

define frame_reads i inputs out off move =
  !frame sp R (W:num -> bool) (r:num -> num) p q h (P:(num -> num) -> num -> (num -> num) -> bool).
    r 31 = sp ==> MOD sp 16 = 0 ==> sp + frame < WORD ==> permits R sp frame ==>
    inputs <= 12 ==> out + 24 + inputs * 8 <= frame ==> p + i * 4 = q ==> q + off < WORD ==>
    (!k. i <= k ==> k < inputs ==> r k = load 8 h (sp + out + 24 + k * 8)) ==>
    (!u. u 31 = sp ==> u 30 = q + 4 ==>
      (!k. k < inputs ==> u k = load 8 h (sp + out + 24 + k * 8)) ==> P u (q + off) h) ==>
    move R W r p h P;

theorem frame_reads_end: !inputs out off. frame_reads 0 inputs out off (stack_call off)
proof
  intro; unfold [frame_reads_def, stack_call_def]; intro
  have pc "p = q" { arith }
  rewrite [pc]; split { assumption }
  apply h10 { simp [UPDATE_def, h1] } { simp [UPDATE_def] }
  intro; have neq "~(k = 30)" { arith }
  simp [UPDATE_def, neq]; apply h9 >> arith
qed

theorem frame_reads_step: !i j inputs out slot off move.
  j = i + 1 ==> i < inputs ==> slot = out + 24 + i * 8 ==>
  frame_reads i inputs out off move ==>
  frame_reads j inputs out off (stack_load i slot move)
proof
  intro; unfold_at h4 [frame_reads_def]; unfold [frame_reads_def]; intro
  unfold [stack_load_def]; rewrite [h5]; conjs
  { assumption } { arith } { apply frame_slot "frame" >> { assumption | arith } }
  apply h4 "frame" "sp" "R" "W" "UPDATE r i (load 8 h (sp + slot))" "p + 4" "q"
  { have neq "~(31 = i)" { arith }; simp [UPDATE_def, neq, h5] }
  { assumption } { assumption } { assumption } { assumption } { assumption }
  { arith } { assumption }
  { intro; cases "k = i"
    { have at_k "sp + slot = sp + out + 24 + k * 8" { arith }
      rewrite [at_k]; simp [UPDATE_def, h17] }
    simp [UPDATE_def, h17]; apply h13 >> arith }
  { assumption }
qed

theorem frame_call_intro: !span off move inputs frame out start dest resume image.
  inputs <= 12 ==> out + 24 + inputs * 8 <= frame ==> aligned start ==>
  start + inputs * 4 + off = dest ==> start + inputs * 4 + 4 = resume ==>
  dest <= extent image ==> frame_reads inputs inputs out off move ==>
  site_at start (stack_block span move) image ==>
  frame_call inputs frame out start dest resume image
proof
  intro; unfold_at h7 [frame_reads_def]; unfold [frame_call_def]; intro
  apply frame_site "start" "span" "move" "image" "p"
  { assumption } { assumption } { simp } { assumption } { assumption } { assumption }
  { assumption } { rewrite [h13]; assumption } { arith }
  apply h7 "frame" "sp" "R" "W" "r" "p + start" "p + start + inputs * 4"
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { arith } { arith } { intro; arith }
  intro; exists "u"
  have pc "p + start + inputs * 4 + off = p + dest" { arith }
  conjs { rewrite [pc] } { assumption } { arith } { assumption }
qed

theorem frame_result_intro: !span both frame out start stop image.
  out + 24 <= frame ==> aligned start ==> stop = (if both then start + 8 else start + 4) ==>
  site_at start (stack_block span
    (if both then stack_store 1 (out + 8) (stack_store 0 (out + 16) stack_next)
     else stack_store 0 (out + 8) stack_next)) image ==>
  frame_result both frame out start stop image
proof
  intro; unfold [frame_result_def]; intro
  apply frame_site "start" "span" "if both then stack_store 1 (out + 8) (stack_store 0 (out + 16) stack_next) else stack_store 0 (out + 8) stack_next" "image" "p"
  { assumption } { assumption } { simp } { assumption } { assumption } { assumption }
  { assumption } { rewrite [h9]; assumption } { arith }
  have status "permits W (sp + (out + 8)) 8" { apply frame_slot "frame" >> { assumption | arith } }
  have result "permits W (sp + (out + 16)) 8" { apply frame_slot "frame" >> { assumption | arith } }
  have slot1 "sp + (out + 8) = sp + out + 8" { arith }
  have slot2 "sp + (out + 16) = sp + out + 16" { arith }
  cases "both:bool"
  { simp_at h3 [h15]
    rewrite [h15, select_yes, stack_store_def, stack_next_def, h9]
    conjs { assumption } { arith } { assumption } { assumption } { arith } { assumption }
    rewrite [slot1, slot2]
    exists "store 8 (store 8 h (sp + out + 8) (r 1)) (sp + out + 16) (r 0)"
    have pc "p + start + 4 + 4 = p + stop" { arith }
    conjs { rewrite [pc] }
    { apply frame_packed { intro; unfold [byte_in_def]; split >> arith }
      apply frame_packed { intro; unfold [byte_in_def]; split >> arith } { apply frame_empty } }
    { have saved "load 8 (store 8 (store 8 h (sp + out + 8) (r 1)) (sp + out + 16) (r 0)) (sp + out + 8) = load 8 (store 8 h (sp + out + 8) (r 1)) (sp + out + 8)"
      { apply frame_preserve; arith }
      rewrite [saved]; apply frame_roundtrip; apply h14; assumption }
    { intro; apply frame_roundtrip; assumption } }
  simp_at h3 [h15]
  rewrite [h15, select_no, stack_store_def, stack_next_def, h9]
  conjs { assumption } { arith } { assumption }
  rewrite [slot1]; exists "store 8 h (sp + out + 8) (r 0)"
  have pc "p + start + 4 = p + stop" { arith }
  conjs { rewrite [pc] }
  { apply frame_packed { intro; unfold [byte_in_def]; split >> arith } { apply frame_empty } }
  { apply frame_roundtrip; assumption } { simp }
qed

theorem frame_return_intro: !span both frame out start image.
  out + 24 <= frame ==> aligned start ==>
  site_at start (stack_block span
    (if both then stack_load 0 (out + 16) (stack_load 1 (out + 8) (stack_load 30 out (stack_add frame stack_return)))
     else stack_load 0 (out + 8) (stack_load 30 out (stack_add frame stack_return)))) image ==>
  frame_return both frame out start image
proof
  intro; unfold [frame_return_def]; intro
  apply frame_site "start" "span" "if both then stack_load 0 (out + 16) (stack_load 1 (out + 8) (stack_load 30 out (stack_add frame stack_return))) else stack_load 0 (out + 8) (stack_load 30 out (stack_add frame stack_return))" "image" "p"
  { assumption } { assumption } { simp } { assumption } { assumption } { assumption }
  { assumption } { rewrite [h8]; assumption } { arith }
  have link "permits R (sp + out) 8" { apply frame_slot "frame" >> { assumption | arith } }
  have status "permits R (sp + out + 8) 8" { rewrite [add_assoc]; apply frame_slot "frame" >> { assumption | arith } }
  have result "permits R (sp + out + 16) 8" { rewrite [add_assoc]; apply frame_slot "frame" >> { assumption | arith } }
  have slot1 "sp + (out + 8) = sp + out + 8" { arith }
  have slot2 "sp + (out + 16) = sp + out + 16" { arith }
  cases "both:bool"
  { simp [h14, stack_load_def, stack_add_def, stack_return_def, UPDATE_def, h8, h9, h10, h11, h13, link, status, result]
    conjs { arith } { arith } { arith }
    exists "UPDATE (UPDATE (UPDATE (UPDATE r 0 (load 8 h (sp + (out + 16)))) 1 (load 8 h (sp + (out + 8)))) 30 (load 8 h (sp + out))) 31 (sp + frame)"
    simp [UPDATE_def, slot1, slot2] }
  simp [h14, stack_load_def, stack_add_def, stack_return_def, UPDATE_def, h8, h9, h10, h11, h13, link, status]
  conjs { arith } { arith }
  exists "UPDATE (UPDATE (UPDATE r 0 (load 8 h (sp + (out + 8)))) 30 (load 8 h (sp + out))) 31 (sp + frame)"
  simp [UPDATE_def, slot1]
qed
