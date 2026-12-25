define order w =
  if names18 w then Quiet else if is_ldapr w then First (if DIV w 1024 = 4075504 then 8 else 4) 1 (MOD w 32) (MOD (DIV w 32) 32)
  else if is_stlr w then Last (if DIV w 1024 = 3287039 then 8 else 4) T (MOD w 32) (MOD (DIV w 32) 32) else Quiet;

theorem order_stops: !w. order w = Quiet \/ understood w = Undefined
proof
  intro; by_cases "names18 w" { left; unfold [order_def]; simp [h1] }
  by_cases "is_ldapr w" { right; apply understood_none; apply ldapr_stops; assumption }
  by_cases "is_stlr w" { right; apply understood_none; apply stlr_stops; assumption }
  left; unfold [order_def]; simp [h1, h2, h3]
qed

define text_act lo hi (h:num -> num) (door:num -> act) p =
  if lo <= p /\ p + 4 <= hi then (if aligned p then order (word (h p) (h (p + 1)) (h (p + 2)) (h (p + 3))) else Quiet) else door p;

theorem text_decent: !lo hi h door. decent (within lo hi (fetch h)) (text_act lo hi h door)
proof
  intro; unfold [decent_def]; intro; unfold [within_def, text_act_def]
  by_cases "lo <= p /\ p + 4 <= hi"
  { simp [h1]; unfold [fetch_def]; by_cases "aligned p"
    { simp [h2]; note o order_stops "word (h p) (h (p + 1)) (h (p + 2)) (h (p + 3))"; cases o { left; assumption } { right; assumption } }
    { simp [h2] } }
  { right; simp [h1] }
qed

define one_door p = if p = 65536 then Rest else Quiet;
