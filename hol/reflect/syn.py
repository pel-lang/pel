from base import *


def syntax():
    return r'''
datatype sx = Sl num | Sr num | Sv num | Sq num | Swadd sx sx | Swsub sx sx | Swmul sx sx | Splus sx sx | Sdiv sx sx | Smod sx sx | Sat sx sx | Sput sx sx sx | Site sx sx sx | Ceq sx sx | Cle sx sx | Clt sx sx | Cnot sx | Cand sx sx | Ctrue | Cz | Cc | Cnf | Cvf | Cng sx sx | Cov sx sx;

datatype env = Env (num -> num) (num -> num) (num -> seq) bool bool bool bool;

primrec erb: (!r v s z c n w. erb (Env r v s z c n w) = r);

primrec eva: (!r v s z c n w. eva (Env r v s z c n w) = v);

primrec eqv: (!r v s z c n w. eqv (Env r v s z c n w) = s);

primrec ezf: (!r v s z c n w. ezf (Env r v s z c n w) <=> z);

primrec ecf: (!r v s z c n w. ecf (Env r v s z c n w) <=> c);

primrec enf: (!r v s z c n w. enf (Env r v s z c n w) <=> n);

primrec evf: (!r v s z c n w. evf (Env r v s z c n w) <=> w);

define sone n = SCons n SNil;

define snv s = sq_at s 0;

define sbit b = if b then 1 else 0;

primrec sem:
  (!n e. sem (Sl n) e = sone n) /\
  (!i e. sem (Sr i) e = sone (erb e i)) /\
  (!i e. sem (Sv i) e = sone (eva e i)) /\
  (!i e. sem (Sq i) e = eqv e i) /\
  (!a b e. sem (Swadd a b) e = sone (WADD (snv (sem a e)) (snv (sem b e)))) /\
  (!a b e. sem (Swsub a b) e = sone (WSUB (snv (sem a e)) (snv (sem b e)))) /\
  (!a b e. sem (Swmul a b) e = sone (WMUL (snv (sem a e)) (snv (sem b e)))) /\
  (!a b e. sem (Splus a b) e = sone (snv (sem a e) + snv (sem b e))) /\
  (!a b e. sem (Sdiv a b) e = sone (DIV (snv (sem a e)) (snv (sem b e)))) /\
  (!a b e. sem (Smod a b) e = sone (MOD (snv (sem a e)) (snv (sem b e)))) /\
  (!a i e. sem (Sat a i) e = sone (sq_at (sem a e) (snv (sem i e)))) /\
  (!a i v e. sem (Sput a i v) e = sq_put (sem a e) (snv (sem i e)) (snv (sem v e))) /\
  (!c a b e. sem (Site c a b) e = (if snv (sem c e) = 0 then sem b e else sem a e)) /\
  (!a b e. sem (Ceq a b) e = sone (sbit (snv (sem a e) = snv (sem b e)))) /\
  (!a b e. sem (Cle a b) e = sone (sbit (snv (sem a e) <= snv (sem b e)))) /\
  (!a b e. sem (Clt a b) e = sone (sbit (snv (sem a e) < snv (sem b e)))) /\
  (!a e. sem (Cnot a) e = sone (sbit (snv (sem a e) = 0))) /\
  (!a b e. sem (Cand a b) e = sone (sbit (~(snv (sem a e) = 0) /\ ~(snv (sem b e) = 0)))) /\
  (!e. sem Ctrue e = sone 1) /\
  (!e. sem Cz e = sone (sbit (ezf e))) /\
  (!e. sem Cc e = sone (sbit (ecf e))) /\
  (!e. sem Cnf e = sone (sbit (enf e))) /\
  (!e. sem Cvf e = sone (sbit (evf e))) /\
  (!a b e. sem (Cng a b) e = sone (sbit (aneg 1 (MOD (asum 1 1 (snv (sem a e)) (snv (sem b e)) T) (alim 1))))) /\
  (!a b e. sem (Cov a b) e = sone (sbit (aov 1 1 (snv (sem a e)) (snv (sem b e)) T)));

define xval e x = snv (sem x e);

define xbool e x = ~(snv (sem x e) = 0);

define xseq e x = sem x e;

theorem snv_one: !n. snv (sone n) = n
proof intro; unfold [snv_def, sone_def, sq_at_def]; simp qed

theorem sbit_nz: !b. ~(sbit b = 0) <=> b
proof intro; unfold [sbit_def]; cases "b:bool" >> simp qed

theorem xval_rules: (!e n. xval e (Sl n) = n) /\ (!e i. xval e (Sr i) = erb e i) /\ (!e i. xval e (Sv i) = eva e i) /\
  (!e a b. xval e (Swadd a b) = WADD (xval e a) (xval e b)) /\ (!e a b. xval e (Swsub a b) = WSUB (xval e a) (xval e b)) /\
  (!e a b. xval e (Swmul a b) = WMUL (xval e a) (xval e b)) /\ (!e a b. xval e (Splus a b) = xval e a + xval e b) /\
  (!e a b. xval e (Sdiv a b) = DIV (xval e a) (xval e b)) /\ (!e a b. xval e (Smod a b) = MOD (xval e a) (xval e b)) /\
  (!e a i. xval e (Sat a i) = sq_at (xseq e a) (xval e i)) /\ (!e c a b. xval e (Site c a b) = (if xbool e c then xval e a else xval e b))
proof
  conjs >> { intro; unfold [xval_def, xseq_def, xbool_def, sem_def, snv_one]; { simp [] | { cases "snv (sem c e) = 0" { have h "snv (sem c e) = 0" { assumption }; simp [h] } { have h "~(snv (sem c e) = 0)" { assumption }; simp [h] } } } }
qed

theorem xbool_rules: (!e a b. xbool e (Ceq a b) <=> xval e a = xval e b) /\ (!e a b. xbool e (Cle a b) <=> xval e a <= xval e b) /\
  (!e a b. xbool e (Clt a b) <=> xval e a < xval e b) /\ (!e a. xbool e (Cnot a) <=> ~xbool e a) /\
  (!e a b. xbool e (Cand a b) <=> xbool e a /\ xbool e b) /\ (!e. xbool e Ctrue <=> T) /\ (!e. xbool e Cz <=> ezf e) /\ (!e. xbool e Cc <=> ecf e) /\
  (!e. xbool e Cnf <=> enf e) /\ (!e. xbool e Cvf <=> evf e) /\ (!e a b. xbool e (Cng a b) <=> aneg 1 (MOD (asum 1 1 (xval e a) (xval e b) T) (alim 1))) /\ (!e a b. xbool e (Cov a b) <=> aov 1 1 (xval e a) (xval e b) T)
proof
  conjs >> { intro; unfold [xval_def, xbool_def, sem_def, snv_one, sbit_nz]; simp [] }
qed

theorem xseq_rules: (!e i. xseq e (Sq i) = eqv e i) /\ (!e a i v. xseq e (Sput a i v) = sq_put (xseq e a) (xval e i) (xval e v))
proof
  conjs >> { intro; unfold [xval_def, xseq_def, sem_def]; simp [] }
qed
'''
