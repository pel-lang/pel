define public_owns h b i p =
  (p = 0 /\ i < sq_len b) \/
  (p = 1 /\ i = sq_len b /\ sq_at h 6 = 1) \/
  (p = 2 /\ sq_len b + sq_at h 6 <= i /\ i < sq_len b + sq_at h 6 + sq_at h 0) \/
  (p = 3 /\ i = sq_len b + sq_at h 6 + sq_at h 0 /\ sq_at h 4 = 1);

define public_conserved h a b =
  sq_len a = sq_len b + sq_at h 6 + sq_at h 0 + sq_at h 4 /\
  (!i. i < sq_len b ==> sq_at b i = sq_at a i) /\
  (!i. i < sq_len a ==> ?p. public_owns h b i p) /\
  (!i p. public_owns h b i p ==> i < sq_len a) /\
  (!i p q. public_owns h b i p /\ public_owns h b i q ==> p = q) /\
  (sq_at h 3 = 1 /\ sq_at h 6 = 0 /\ sq_at h 0 = 0 ==> b = a);

theorem mail_partition: !h a b. public_queue h a b ==> public_conserved h a b
proof
  unfold [public_queue_def, spec_queue_def, public_history_def, public_conserved_def]; intro; conjs
  { assumption }
  { assumption }
  { intro; unfold [public_owns_def]
    cases "i < sq_len b" { exists "0"; left; split >> arith }
    cases "i < sq_len b + sq_at h 6" { exists "1"; right; left; conjs >> arith }
    cases "i < sq_len b + sq_at h 6 + sq_at h 0" { exists "2"; right; right; left; conjs >> arith }
    exists "3"; right; right; right; conjs >> arith }
  { unfold [public_owns_def]; intro; close }
  { unfold [public_owns_def]; intro; close }
  { intro; apply sq_ext { arith } { assumption } }
qed

define public_unit x = sq_push SNil x;
define public_incoming op x r a = if op = 0 /\ r = 1 then sq_push a x else a;
define public_outgoing op r b = if op = 3 /\ r < 256 then sq_push b r else b;
define public_result h a b op =
  if op = 0 then (if sq_at h 3 + sq_at h 4 = 0 then 1 else 0) else
  if op = 1 then (if sq_at h 4 = 0 \/ sq_at h 0 = sq_at h 2 then 0 else 1) else
  if op = 2 then (if sq_at h 6 = 0 then (if sq_at h 0 = 0 then sq_at h 3 * 2 else 1) else 0) else
  if op = 3 then (if sq_at h 6 = 0 then 256 else sq_at a (sq_len b)) else
  (if sq_at h 4 = 0 then 1 else 0);
define public_effect h a b op x t r =
  public_queue t (public_incoming op x r a) (public_outgoing op r b) /\
  sq_at t 2 = sq_at h 2 /\ (sq_at h 3 = 1 ==> sq_at t 3 = 1) /\
  r = public_result h a b op /\
  ((~(op = 3) /\ r = 0) \/ (op = 3 /\ r = 256) ==> t = h) /\
  (op = 2 /\ r = 2 ==> sq_at h 3 = 1 /\ b = a);

theorem mail_offer_step: !h a b x t r.
  public_queue h a b /\ x < 256 /\
  (port_offer_requires (public_unit x) h ==> port_offer_ensures (public_unit x) h t r) ==>
    port_offer_requires (public_unit x) h /\ public_effect h a b 0 x t r
proof
  intro
  have l "sq_len (public_unit x) = 1" { simp [public_unit_def] }
  have v "sq_at (public_unit x) 0 = x" { simp [public_unit_def] }
  have bnd "sq_at (public_unit x) 0 < 256" { arith }
  use port_offer_law "public_unit x" "h" "a" "b"; use h3; use h5 "t" "r"
  split { assumption }; unfold [public_effect_def, public_incoming_def, public_outgoing_def, public_result_def]
  cases "sq_at h 3 + sq_at h 4 = 0"
  { use h8; unfold_at h11 [v]; simp []; intro; arith }
  { use h7; simp [] }
qed

theorem mail_send_step: !h a b x t r.
  public_queue h a b /\ (port_send_requires SNil h ==> port_send_ensures SNil h t r) ==>
    port_send_requires SNil h /\ public_effect h a b 1 x t r
proof
  intro; have l "sq_len SNil = 0" { simp [] }
  use port_send_law "SNil" "h" "a" "b"; use h2; use h4 "t" "r"
  split { assumption }; unfold [public_effect_def, public_incoming_def, public_outgoing_def, public_result_def]
  cases "sq_at h 4 = 0"
  { have no "sq_at h 4 = 0 \/ sq_at h 0 = sq_at h 2" { left; assumption }
    use h6; simp [] }
  { cases "sq_at h 0 = sq_at h 2"
    { have no "sq_at h 4 = 0 \/ sq_at h 0 = sq_at h 2" { right; assumption }
      use h6; simp [] }
    { have lt "sq_at h 0 < sq_at h 2" { unfold_at h1 [public_queue_def, spec_queue_def]; arith }
      use h7; simp [] } }
qed

theorem mail_receive_step: !h a b x t r.
  public_queue h a b /\ (port_receive_requires SNil h ==> port_receive_ensures SNil h t r) ==>
    port_receive_requires SNil h /\ public_effect h a b 2 x t r
proof
  intro; have l "sq_len SNil = 0" { simp [] }
  use port_receive_law "SNil" "h" "a" "b"; use h2; use h4 "t" "r"
  split { assumption }; unfold [public_effect_def, public_incoming_def, public_outgoing_def, public_result_def]
  cases "sq_at h 6 = 0"
  { cases "sq_at h 0 = 0"
    { use h8; simp []
      have done "sq_at h 3 = 1 /\ sq_at h 6 = 0 /\ sq_at h 0 = 0 ==> b = a"
        { use mail_partition "h" "a" "b"; unfold_at h13 [public_conserved_def]; assumption }
      intro; have sealed "sq_at h 3 = 1" { arith }; split { assumption } { apply done >> assumption } }
    { use h6; simp [] } }
  { use h7; simp [] }
qed

theorem mail_consume_step: !h a b x t r.
  public_queue h a b /\ (port_consume_requires SNil h ==> port_consume_ensures SNil h t r) ==>
    port_consume_requires SNil h /\ public_effect h a b 3 x t r
proof
  intro; have l "sq_len SNil = 0" { simp [] }
  use port_consume_law "SNil" "h" "a" "b"; use h2; use h4 "t" "r"
  split { assumption }; unfold [public_effect_def, public_incoming_def, public_outgoing_def, public_result_def]
  cases "sq_at h 6 = 0"
  { use h6; simp [] }
  { use h7; simp []; ifs; split { unfold_at h11 [h10]; assumption } { intro; arith } }
qed

theorem mail_seal_step: !h a b x t r.
  public_queue h a b /\ (pel_main_requires SNil h ==> pel_main_ensures SNil h t r) ==>
    pel_main_requires SNil h /\ public_effect h a b 4 x t r
proof
  intro; have l "sq_len SNil = 0" { simp [] }
  use pel_public_law "SNil" "h" "a" "b"; use h2; use h4 "t" "r"
  split { assumption }; unfold [public_effect_def, public_incoming_def, public_outgoing_def, public_result_def]
  cases "sq_at h 4 = 0"
  { use h7; simp [] }
  { use h6; simp [] }
qed

define public_need offer send receive consume seal op x h =
  if op = 0 then offer (public_unit x) h else
  if op = 1 then send SNil h else
  if op = 2 then receive SNil h else
  if op = 3 then consume SNil h else seal SNil h;
define public_give offer send receive consume seal op x h t r =
  if op = 0 then offer (public_unit x) h t r else
  if op = 1 then send SNil h t r else
  if op = 2 then receive SNil h t r else
  if op = 3 then consume SNil h t r else seal SNil h t r;
define public_call need give op x h t r =
  op <= 4 /\ x < 256 /\ (need op x h ==> give op x h t r);
define mail_need = public_need port_offer_requires port_send_requires port_receive_requires port_consume_requires pel_main_requires;
define mail_give = public_give port_offer_ensures port_send_ensures port_receive_ensures port_consume_ensures pel_main_ensures;

theorem mail_step: !h a b op x t r.
  public_queue h a b /\ public_call mail_need mail_give op x h t r ==>
    mail_need op x h /\ public_effect h a b op x t r
proof
  unfold [public_call_def, mail_need_def, mail_give_def]; intro
  cases "op = 0"
  { simp_at h4 [public_need_def, public_give_def]; simp [public_need_def]; apply mail_offer_step >> assumption }
  cases "op = 1"
  { simp_at h4 [public_need_def, public_give_def]; simp [public_need_def]; apply mail_send_step >> assumption }
  cases "op = 2"
  { simp_at h4 [public_need_def, public_give_def]; simp [public_need_def]; apply mail_receive_step >> assumption }
  cases "op = 3"
  { simp_at h4 [public_need_def, public_give_def]; simp [public_need_def]; apply mail_consume_step >> assumption }
  have four "op = 4" { arith }
  simp_at h4 [public_need_def, public_give_def]; simp [public_need_def]; apply mail_seal_step >> assumption
qed

define public_run need give n h op x r a b =
  !i. i < n ==>
    public_call need give (op i) (x i) (h i) (h (i + 1)) (r i) /\
    a (i + 1) = public_incoming (op i) (x i) (r i) (a i) /\
    b (i + 1) = public_outgoing (op i) (r i) (b i);

theorem mail_run: !n h op x r a b.
  public_queue (h 0) (a 0) (b 0) /\ public_run mail_need mail_give n h op x r a b ==>
  public_queue (h n) (a n) (b n) /\ sq_at (h n) 2 = sq_at (h 0) 2 /\
  (!i. i < n ==> mail_need (op i) (x i) (h i) /\
    public_effect (h i) (a i) (b i) (op i) (x i) (h (i + 1)) (r i))
proof
  apply num_induct
  { intro; conjs >> { assumption | { simp [] } | { intro; arith } } }
  { intro
    have prior "public_run mail_need mail_give n h op x r a b"
      { unfold_at h3 [public_run_def, sq_suc_plus]; unfold [public_run_def]; intro; apply h3; arith }
    use h1 "h" "op" "x" "r" "a" "b"
    unfold_at h3 [public_run_def, sq_suc_plus]
    have lt "n < n + 1" { arith }; use h3 "n"
    use mail_step "h n" "a n" "b n" "op n" "x n" "h (n + 1)" "r n"
    rewrite [sq_suc_plus]; conjs
    { rewrite [h8, h9]; unfold_at h11 [public_effect_def]; assumption }
    { unfold_at h11 [public_effect_def]; arith }
    { intro; cases "i = n"
      { have e "i = n" { assumption }; rewrite [e]; split >> assumption }
      { apply h6; arith } } }
qed

define public_safety init created need give =
  !n start cap first h op x r a b.
    264 <= sq_len start /\ 0 < cap /\ cap < 256 /\
    (init (public_unit cap) start ==> created (public_unit cap) start (h 0) first) /\
    a 0 = SNil /\ b 0 = SNil /\ public_run need give n h op x r a b ==>
      init (public_unit cap) start /\ first = 1 /\
      (!j. j <= n ==> sq_at (h j) 2 = cap /\ public_queue (h j) (a j) (b j) /\
        public_conserved (h j) (a j) (b j)) /\
      (!i. i < n ==> need (op i) (x i) (h i) /\
        public_effect (h i) (a i) (b i) (op i) (x i) (h (i + 1)) (r i));

theorem mail_safety: public_safety port_init_requires port_init_ensures mail_need mail_give
proof
  unfold [public_safety_def]; intro
  have l "sq_len (public_unit cap) = 1" { simp [public_unit_def] }
  have v "sq_at (public_unit cap) 0 = cap" { simp [public_unit_def] }
  have pos "0 < sq_at (public_unit cap) 0" { arith }
  have small "sq_at (public_unit cap) 0 < 256" { arith }
  use port_init_law "public_unit cap" "start"; use h4; use h9 "h 0" "first"
  have initial "public_queue (h 0) (a 0) (b 0)" { rewrite [h5, h6]; assumption }
  use mail_run "n" "h" "op" "x" "r" "a" "b"
  conjs >> { assumption | {
    intro
    have prefix "public_run mail_need mail_give j h op x r a b"
      { unfold_at h7 [public_run_def]; unfold [public_run_def]; intro; apply h7; arith }
    use mail_run "j" "h" "op" "x" "r" "a" "b"
    conjs >> { assumption | arith | { apply mail_partition; assumption } } } }
qed

define public_work h = 2 * sq_at h 0 + sq_at h 6;
define public_drain need give =
  !h a b op x t r. public_queue h a b /\ sq_at h 3 = 1 /\
    op = (if sq_at h 6 = 0 then 2 else 3) /\ public_call need give op x h t r ==>
    need op x h /\ sq_at t 3 = 1 /\
    (0 < public_work h ==> public_work t + 1 = public_work h) /\
    (public_work h = 0 ==> op = 2 /\ r = 2 /\ b = a /\ t = h);

theorem mail_drain: public_drain mail_need mail_give
proof
  unfold [public_drain_def]; intro
  use mail_step "h" "a" "b" "op" "x" "t" "r"
  unfold_at h6 [public_effect_def]; use h8
  have l "sq_len SNil = 0" { simp [] }
  unfold_at h4 [public_call_def]
  use h14
  conjs
  { assumption }
  { assumption }
  {
    intro; unfold [public_work_def]
    cases "sq_at h 6 = 0"
    { have recv "op = 2" { simp_at h3 []; assumption }
      simp_at h15 [mail_give_def, public_give_def]
      have nonempty "~(sq_at h 0 = 0)" { unfold_at h16 [public_work_def]; arith }
      use port_receive_law "SNil" "h" "a" "b"; use h19 "t" "public_result h a b 2"; use h20; arith }
    { have pop "op = 3" { simp_at h3 []; assumption }
      simp_at h15 [mail_give_def, public_give_def]
      have full "sq_at h 6 = 1" { unfold_at h1 [public_queue_def, spec_queue_def]; arith }
      unfold_at h15 [port_consume_ensures_def]; use h18
      have n "sq_at t 0 = sq_at h 0" { simp [sq_at_put_if] }
      have z "sq_at t 6 = 0" { have bnd "6 < sq_len h" { unfold_at h1 [public_queue_def, spec_queue_def]; arith }
        simp [sq_at_put_if, bnd] }
      arith } }
    { intro; unfold_at h16 [public_work_def]
      have empty "sq_at h 0 = 0" { arith }; have free "sq_at h 6 = 0" { arith }
      have recv "op = 2" { simp_at h3 []; assumption }
      simp_at h15 [mail_give_def, public_give_def]
      use port_receive_law "SNil" "h" "a" "b"; use h18 "t" "public_result h a b 2"; use h21
      have end "r = 2" { rewrite [h9, recv]; arith }; use h11
      conjs >> assumption }
qed

define public_protocol init created offer offered send sent receive received consume consumed seal sealed =
  public_safety init created
    (public_need offer send receive consume seal) (public_give offered sent received consumed sealed) /\
  public_drain (public_need offer send receive consume seal) (public_give offered sent received consumed sealed);

theorem pel_protocol:
  public_protocol port_init_requires port_init_ensures port_offer_requires port_offer_ensures
    port_send_requires port_send_ensures port_receive_requires port_receive_ensures
    port_consume_requires port_consume_ensures pel_main_requires pel_main_ensures
proof
  unfold [public_protocol_def]; split
  { use mail_safety; unfold_at h1 [mail_need_def, mail_give_def]; assumption }
  { use mail_drain; unfold_at h1 [mail_need_def, mail_give_def]; assumption }
qed
