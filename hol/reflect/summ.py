from base import *


def summaries():
    return r'''
theorem mod_lt: !a n. a < n ==> MOD a n = a
proof intro; apply arith_mod "a" "n" "0" "a" >> arith qed

theorem mod_addl: !a b n. 0 < n ==> MOD (MOD a n + b) n = MOD (a + b) n
proof
  intro
  have d1 "a = n * DIV a n + MOD a n /\ MOD a n < n" { apply div_mod; assumption }
  have d2 "MOD a n + b = n * DIV (MOD a n + b) n + MOD (MOD a n + b) n /\ MOD (MOD a n + b) n < n" { apply div_mod; assumption }
  have x "MOD (a + b) n = MOD (MOD a n + b) n" {
    apply arith_mod "a + b" "n" "DIV a n + DIV (MOD a n + b) n" "MOD (MOD a n + b) n" >> {
      { cases d1; cases d2; rewrite [mult_add]
        have m1 "DIV a n * n = n * DIV a n" { apply arith_mult_comm }
        have m2 "DIV (MOD a n + b) n * n = n * DIV (MOD a n + b) n" { apply arith_mult_comm }
        rewrite [m1, m2]; arith } | { cases d2; assumption } } }
  rewrite [x]
qed

theorem mod_addr: !a b n. 0 < n ==> MOD (a + MOD b n) n = MOD (a + b) n
proof intro; have c "a + MOD b n = MOD b n + a" { arith }; have d "a + b = b + a" { arith }; rewrite [c, d]; apply mod_addl; assumption qed

theorem word_pos: 0 < WORD
proof simp [WORD_def] qed

define sk x = MOD x 4;

define sa x = MOD (DIV x 4) 64;

define so x = DIV x 256;

define sm k a o = k + 4 * a + 256 * o;

theorem sm_parts: !k a o. k < 4 ==> a < 64 ==> sk (sm k a o) = k /\ sa (sm k a o) = a /\ so (sm k a o) = o
proof
  intro; unfold [sk_def, sa_def, so_def, sm_def]
  have d "DIV (k + 4 * a + 256 * o) 4 = a + 64 * o" { apply arith_div "k + 4 * a + 256 * o" "4" "a + 64 * o" "k" >> arith }
  rewrite [d]
  conjs
  { apply arith_mod "k + 4 * a + 256 * o" "4" "a + 64 * o" "k" >> arith }
  { apply arith_mod "a + 64 * o" "64" "o" "a" >> arith }
  { apply arith_div "k + 4 * a + 256 * o" "256" "o" "k + 4 * a" >> arith }
qed

define vo r o = if o = 0 then r else WADD r o;

theorem vo_mod: !r o. r < WORD ==> vo r o = MOD (r + o) WORD
proof
  intro; unfold [vo_def]
  cases "o = 0"
  { have z "o = 0" { assumption }; simp [z]; have x "MOD r WORD = r" { apply mod_lt; assumption }; rewrite [x] }
  { have z "~(o = 0)" { assumption }; simp [z, WADD_def] }
qed

define vden e x t = if sk x = 0 then so x else if sk x = 1 then vo (erb e (sa x)) (so x) else xval e t;

theorem vden_op: !e t. vden e 2 t = xval e t
proof intro; unfold [vden_def, sk_def]; simp qed

define sxof x t = if sk x = 0 then Sl (so x) else if sk x = 1 then (if so x = 0 then Sr (sa x) else Swadd (Sr (sa x)) (Sl (so x))) else t;

theorem sxof_ok: !e x t. xval e (sxof x t) = vden e x t
proof
  intro; unfold [sxof_def, vden_def, vo_def]
  cases "sk x = 0" { have h "sk x = 0" { assumption }; simp [h, xval_rules] } {
    have h "~(sk x = 0)" { assumption }
    cases "sk x = 1" { have h1 "sk x = 1" { assumption }; cases "so x = 0" >> { simp [h, h1, xval_rules] } } { have h1 "~(sk x = 1)" { assumption }; simp [h, h1] } }
qed

define vaddop x y = (~(sk x = 0 /\ sk y = 0) /\ ~(sk x = 1 /\ sk y = 0) /\ ~(sk x = 0 /\ sk y = 1));

define vaddx x y = if vaddop x y then 2 else if sk x = 0 /\ sk y = 0 then sm 0 0 (WADD (so x) (so y))
  else if sk x = 1 then sm 1 (sa x) (MOD (so x + so y) WORD) else sm 1 (sa y) (MOD (so x + so y) WORD);

define vaddt x t y u = if vaddop x y then Swadd (sxof x t) (sxof y u) else Sl 0;

theorem sa_lt: !x. sa x < 64
proof intro; unfold [sa_def]; have d "MOD (DIV x 4) 64 < 64 /\ DIV x 4 = 64 * DIV (DIV x 4) 64 + MOD (DIV x 4) 64" { use div_mod "DIV x 4" "64"; simp_at h1 []; cases h1; conjs >> assumption }; cases d; assumption qed

theorem sk_sm: !k a o. k < 4 ==> a < 64 ==> sk (sm k a o) = k
proof intro; have p "sk (sm k a o) = k /\ sa (sm k a o) = a /\ so (sm k a o) = o" { apply sm_parts >> assumption }; cases p; assumption qed

theorem sa_sm: !k a o. k < 4 ==> a < 64 ==> sa (sm k a o) = a
proof intro; have p "sk (sm k a o) = k /\ sa (sm k a o) = a /\ so (sm k a o) = o" { apply sm_parts >> assumption }; cases p; assumption qed

theorem so_sm: !k a o. k < 4 ==> a < 64 ==> so (sm k a o) = o
proof intro; have p "sk (sm k a o) = k /\ sa (sm k a o) = a /\ so (sm k a o) = o" { apply sm_parts >> assumption }; cases p; assumption qed

theorem vden_lit: !e o t. vden e (sm 0 0 o) t = o
proof intro; have a "sk (sm 0 0 o) = 0" { apply sk_sm >> arith }; have b "so (sm 0 0 o) = o" { apply so_sm >> arith }; unfold [vden_def]; simp [a, b] qed

theorem vden_var: !e a o t. a < 64 ==> erb e a < WORD ==> vden e (sm 1 a o) t = MOD (erb e a + o) WORD
proof
  intro
  have k "sk (sm 1 a o) = 1" { apply sk_sm >> { arith | assumption } }
  have b "so (sm 1 a o) = o" { apply so_sm >> { arith | assumption } }
  have c "sa (sm 1 a o) = a" { apply sa_sm >> { arith | assumption } }
  unfold [vden_def]; simp [k, b, c]; apply vo_mod; assumption
qed

theorem vden_x1: !e x t. sk x = 1 ==> erb e (sa x) < WORD ==> vden e x t = MOD (erb e (sa x) + so x) WORD
proof intro; have k "sk x = 1" { assumption }; unfold [vden_def]; simp [k]; apply vo_mod; assumption qed

theorem vden_x0: !e x t. sk x = 0 ==> vden e x t = so x
proof intro; have k "sk x = 0" { assumption }; unfold [vden_def]; simp [k] qed

theorem vadd_ok: !e x t y u. (!i. erb e i < WORD) ==> vden e (vaddx x y) (vaddt x t y u) = WADD (vden e x t) (vden e y u)
proof
  intro
  have rb "!i. erb e i < WORD" { assumption }
  cases "vaddop x y"
  { have h "vaddop x y" { assumption }; unfold [vaddx_def, vaddt_def]; simp [h]; rewrite [vden_op, xval_rules, sxof_ok] }
  { have h "~vaddop x y" { assumption }
    have ra "erb e (sa x) < WORD" { apply rb }
    have rc "erb e (sa y) < WORD" { apply rb }
    have xa "sa x < 64" { apply sa_lt }
    have ya "sa y < 64" { apply sa_lt }
    unfold_at h [vaddop_def]
    unfold [vaddx_def, vaddt_def, vaddop_def]
    cases "sk x = 0 /\ sk y = 0"
    { have kx "sk x = 0" { assumption }; have ky "sk y = 0" { assumption }
      have v1 "vden e x t = so x" { apply vden_x0; assumption }; have v2 "vden e y u = so y" { apply vden_x0; assumption }
      simp [kx, ky]; rewrite [vden_lit, v1, v2] }
    { cases "sk x = 1"
      { have kx "sk x = 1" { assumption }
        have ky "sk y = 0" { auto }
        have v1 "vden e x t = MOD (erb e (sa x) + so x) WORD" { apply vden_x1 >> assumption }; have v2 "vden e y u = so y" { apply vden_x0; assumption }
        have v3 "vden e (sm 1 (sa x) (MOD (so x + so y) WORD)) (Sl 0) = MOD (erb e (sa x) + MOD (so x + so y) WORD) WORD" { apply vden_var >> assumption }
        simp [kx, ky]; rewrite [v1, v2, v3, WADD_def]
        have m1 "MOD (MOD (erb e (sa x) + so x) WORD + so y) WORD = MOD (erb e (sa x) + so x + so y) WORD" { apply mod_addl; apply word_pos }
        have m2 "MOD (erb e (sa x) + MOD (so x + so y) WORD) WORD = MOD (erb e (sa x) + (so x + so y)) WORD" { apply mod_addr; apply word_pos }
        rewrite [m1, m2, add_assoc] }
      { have kx "sk x = 0" { auto }
        have ky "sk y = 1" { auto }
        have v1 "vden e x t = so x" { apply vden_x0; assumption }; have v2 "vden e y u = MOD (erb e (sa y) + so y) WORD" { apply vden_x1 >> assumption }
        have v3 "vden e (sm 1 (sa y) (MOD (so x + so y) WORD)) (Sl 0) = MOD (erb e (sa y) + MOD (so x + so y) WORD) WORD" { apply vden_var >> assumption }
        simp [kx, ky]; rewrite [v1, v2, v3, WADD_def]
        have m2 "MOD (erb e (sa y) + MOD (so x + so y) WORD) WORD = MOD (erb e (sa y) + (so x + so y)) WORD" { apply mod_addr; apply word_pos }
        have m3 "MOD (so x + MOD (erb e (sa y) + so y) WORD) WORD = MOD (so x + (erb e (sa y) + so y)) WORD" { apply mod_addr; apply word_pos }
        have c "erb e (sa y) + (so x + so y) = so x + (erb e (sa y) + so y)" { arith }
        rewrite [m2, m3, c] } } }
qed

define vsubop x y = (~(sk x = 0 /\ sk y = 0) /\ ~(sk x = 1 /\ sk y = 0));

define vsubx x y = if vsubop x y then 2 else if sk x = 0 then sm 0 0 (WSUB (so x) (so y)) else sm 1 (sa x) (MOD (so x + DIFF WORD (so y)) WORD);

define vsubt x t y u = if vsubop x y then Swsub (sxof x t) (sxof y u) else Sl 0;

theorem vsub_ok: !e x t y u. (!i. erb e i < WORD) ==> vden e (vsubx x y) (vsubt x t y u) = WSUB (vden e x t) (vden e y u)
proof
  intro
  have rb "!i. erb e i < WORD" { assumption }
  cases "vsubop x y"
  { have h "vsubop x y" { assumption }; unfold [vsubx_def, vsubt_def]; simp [h]; rewrite [vden_op, xval_rules, sxof_ok] }
  { have h "~vsubop x y" { assumption }
    have ra "erb e (sa x) < WORD" { apply rb }
    have xa "sa x < 64" { apply sa_lt }
    unfold_at h [vsubop_def]
    unfold [vsubx_def, vsubt_def, vsubop_def]
    cases "sk x = 0 /\ sk y = 0"
    { have kx "sk x = 0" { assumption }; have ky "sk y = 0" { assumption }
      have v1 "vden e x t = so x" { apply vden_x0; assumption }; have v2 "vden e y u = so y" { apply vden_x0; assumption }
      simp [kx, ky]; rewrite [vden_lit, v1, v2] }
    { have kx "sk x = 1" { auto }
      have ky "sk y = 0" { auto }
      have v1 "vden e x t = MOD (erb e (sa x) + so x) WORD" { apply vden_x1 >> assumption }; have v2 "vden e y u = so y" { apply vden_x0; assumption }
      have v3 "vden e (sm 1 (sa x) (MOD (so x + DIFF WORD (so y)) WORD)) (Sl 0) = MOD (erb e (sa x) + MOD (so x + DIFF WORD (so y)) WORD) WORD" { apply vden_var >> assumption }
      simp [kx, ky]; rewrite [v1, v2, v3, WSUB_def]
      have m1 "MOD (MOD (erb e (sa x) + so x) WORD + DIFF WORD (so y)) WORD = MOD (erb e (sa x) + so x + DIFF WORD (so y)) WORD" { apply mod_addl; apply word_pos }
      have m2 "MOD (erb e (sa x) + MOD (so x + DIFF WORD (so y)) WORD) WORD = MOD (erb e (sa x) + (so x + DIFF WORD (so y))) WORD" { apply mod_addr; apply word_pos }
      rewrite [m1, m2, add_assoc] } }
qed

define ixt o x t = if o = 0 then sxof x t else if sk x = 0 then Sl (o + so x) else Splus (Sl o) (sxof x t);

theorem ixt_ok: !e o x t. xval e (ixt o x t) = o + vden e x t
proof
  intro; unfold [ixt_def]
  cases "o = 0" { have h "o = 0" { assumption }; simp [h, sxof_ok] } {
    have h "~(o = 0)" { assumption }
    cases "sk x = 0" { have k "sk x = 0" { assumption }; have v "vden e x t = so x" { apply vden_x0; assumption }; simp [h, k, xval_rules, v] } {
      have k "~(sk x = 0)" { assumption }; simp [h, k, xval_rules, sxof_ok] } }
qed

define fden e k t b = if k = 0 then F else if k = 1 then T else if k = 2 then xbool e t else b;

theorem fden_bit: !e p t b. fden e (sbit p) t b <=> p
proof intro; unfold [fden_def, sbit_def]; cases "p:bool" { have h "p:bool" { assumption }; simp [h] } { have h "~(p:bool)" { assumption }; simp [h] } qed

theorem fden_op: !e t b. fden e 2 t b <=> xbool e t
proof intro; unfold [fden_def]; simp qed

define cpair x y = (sk x = 0 /\ sk y = 0);

define czk x y = if cpair x y then sbit (so x = so y) else 2;

define czt x t y u = if cpair x y then Ctrue else Ceq (sxof x t) (sxof y u);

define cck x y = if cpair x y then sbit (so y <= so x) else 2;

define cct x t y u = if cpair x y then Ctrue else Cle (sxof y u) (sxof x t);

theorem czk_ok: !e x t y u b. fden e (czk x y) (czt x t y u) b <=> vden e x t = vden e y u
proof
  intro; unfold [czk_def, czt_def]
  cases "cpair x y"
  { have h "cpair x y" { assumption }; have h2 "cpair x y" { assumption }; unfold_at h2 [cpair_def]
    have v1 "vden e x t = so x" { apply vden_x0; cases h2; assumption }; have v2 "vden e y u = so y" { apply vden_x0; cases h2; assumption }
    simp [h]; rewrite [fden_bit, v1, v2] }
  { have h "~cpair x y" { assumption }; simp [h]; rewrite [fden_op, xbool_rules, sxof_ok] }
qed

theorem cck_ok: !e x t y u b. fden e (cck x y) (cct x t y u) b <=> vden e y u <= vden e x t
proof
  intro; unfold [cck_def, cct_def]
  cases "cpair x y"
  { have h "cpair x y" { assumption }; have h2 "cpair x y" { assumption }; unfold_at h2 [cpair_def]
    have v1 "vden e x t = so x" { apply vden_x0; cases h2; assumption }; have v2 "vden e y u = so y" { apply vden_x0; cases h2; assumption }
    simp [h]; rewrite [fden_bit, v1, v2] }
  { have h "~cpair x y" { assumption }; simp [h]; rewrite [fden_op, xbool_rules, sxof_ok] }
qed
'''
