import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
LOGIC = os.path.join(HERE, '..', '..', 'prover', 'theories', 'logic.thy')
RULES = ['cs_movz', 'cs_mov', 'cs_add', 'cs_addi', 'cs_sub', 'cs_subi', 'cs_cmp', 'cs_bne', 'cs_blo', 'cs_bhs', 'cs_cbz', 'cs_branch', 'cs_ldrb0', 'cs_ldrb', 'cs_strb']
NV = 'aneg 1 (MOD (asum 1 1 (r n) (r m) T) (alim 1))'
VV = 'aov 1 1 (r n) (r m) T'


def arg(s, i):
    while s[i] == ' ':
        i += 1
    if s[i] == '(':
        d = 0
        j = i
        while True:
            if s[j] == '(':
                d += 1
            elif s[j] == ')':
                d -= 1
                if d == 0:
                    return s[i:j + 1], j + 1
            j += 1
    j = i
    while j < len(s) and re.match(r'[A-Za-z0-9_\']', s[j]):
        j += 1
    return s[i:j], j


def recst(s, flags):
    out = []
    i = 0
    while True:
        m = re.search(r'\bcst ', s[i:])
        if not m:
            out.append(s[i:])
            return ''.join(out)
        st = i + m.start()
        out.append(s[i:st])
        j = st + 4
        a = []
        for _ in range(5):
            x, j = arg(s, j)
            a.append(x)
        nf, vf = flags(a)
        out.append('cstn %s %s %s %s %s %s %s' % (a[0], a[1], a[2], a[3], nf, vf, a[4]))
        i = j


def port(name, text):
    cmp = name == 'cs_cmp'
    t = text.replace('theorem %s:' % name, 'theorem %s:' % name.replace('cs_', 'cn_'), 1)
    head, rest = t.split('.', 1)
    head = re.sub(r' z c ', ' z c nf vf ', head, count=1)
    if cmp:
        head = head.replace('!z1 c1 ', '!z1 c1 n1 v1 ', 1)
        rest = rest.replace('((r m <= r n) <=> c1) ==>', '((r m <= r n) <=> c1) ==> (%s <=> n1) ==> (%s <=> v1) ==>' % (NV, VV), 1)
    t = head + '.' + rest
    t = recst(t, lambda a: ('n1', 'v1') if cmp and a[2] == 'z1' else ('nf', 'vf'))
    def go(m):
        q = re.findall(r'"[^"]*"', m.group(1))
        q = q[:6] + ['"nf"', '"vf"'] + q[6:11] + (['"n1"', '"v1"'] if cmp else ['"nf"', '"vf"']) + q[11:]
        return 'apply cstn_go ' + ' '.join(q)
    t = re.sub(r'apply cst_go ((?:"[^"]*" ?)+)', go, t)
    t = re.sub(r'(exists "[^"]*") "nf" "vf"', r'\1', t)
    if cmp:
        t = t.replace('rewrite [go_def, h2, h3, h4]', 'rewrite [go_def, h2, h3, h4, h5, h6]')
    t = t.replace('apply cs_know "f" "p" "r" "z" "c"', 'apply cn_know "f" "p" "r" "z" "c" "nf" "vf"')
    t = t.replace('apply cs_ldrb0 ', 'apply cn_ldrb0 ')
    return t


def rules():
    s = open(LOGIC).read()
    out = []
    for n in RULES:
        m = re.search(r'^theorem %s:.*?^qed' % n, s, re.S | re.M)
        out.append(port(n, m.group(0)))
    return out


def cstn():
    out = []
    out.append('define cstn p (r:num -> num) z c nf vf (A:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) s (K:num -> bool) (D:num -> bool) (E:num -> bool) = (cst p r z c A s K D E /\\ (nfl s <=> nf) /\\ (vfl s <=> vf));')
    out.append('''theorem cstn_go: !f p i r z c nf vf A p1 r1 z1 c1 nf1 vf1 A1 Q. f p = i ==> tame i ==>
  ((!y. r y < WORD) ==> !R W D E h. (!q. h q < 256) ==> A D E h ==> rwperm R W D E ==>
    ?h1. go i R W r z c p h nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\\ A1 D E h1 /\\ (!q. ~D q ==> h1 q = h q)) ==>
  tri f (cstn p1 r1 z1 c1 nf1 vf1 A1) Q ==> tri f (cstn p r z c nf vf A) Q
proof
  intro
  have gg "(!y. r y < WORD) ==> !R W D E h. (!q. h q < 256) ==> A D E h ==> rwperm R W D E ==> ?h1. go i R W r z c p h nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\\ A1 D E h1 /\\ (!q. ~D q ==> h1 q = h q)" { assumption }
  apply tri_seq "f" "cstn p r z c nf vf A" "cstn p1 r1 z1 c1 nf1 vf1 A1" "Q" >> { assumption | {
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "cstn p r z c nf vf A s K D E" { assumption }; unfold_at a [cstn_def, cst_def]; assumption } | {
    intro
    have a "cstn p r z c nf vf A (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [cstn_def, cst_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def]
    have fn "fine ra ha" { assumption }
    have er "ra = r" { assumption }
    have ez "za = z" { assumption }
    have ec "ca = c" { assumption }
    have en "nfa = nf" { assumption }
    have ev "vfa = vf" { assumption }
    have ek "K = (\\i. T)" { assumption }
    unfold_at fn [fine_def, er]
    obtain "?h1. go i R W r z c p ha nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\\ A1 D E h1 /\\ (!q. ~D q ==> h1 q = ha q)" { apply gg >> assumption }
    have g "go i R W r z c p ha nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1" { assumption }
    have out "!q. ~D q ==> h1 q = ha q" { assumption }
    have fs "fines (go i R W r z c p ha nf vf)" { apply go_fine; conjs >> { assumption | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [er, ez, ec, en, ev]
    conjs
    { assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { unfold [cstn_def, cst_def, mpc_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def]; conjs >> { simp | assumption } }
      { apply inside_refl }
      { rewrite [ek]; apply keeps_all; unfold [memory_def]; intro; apply out; assumption } } } } } }
qed''')
    out.append('''theorem cstn_weak: !f p r z c nf vf A Q. tri f (cst p r z c A) Q ==> tri f (cstn p r z c nf vf A) Q
proof
  intro
  unfold [tri_def]; intro
  have a "cstn p r z c nf vf A s K D E" { assumption }
  unfold_at a [cstn_def]
  apply tri_at "f" "cst p r z c A" "Q" >> assumption
qed''')
    out.append('''theorem cstn_all: !f p r z c A Q. (!nf vf. tri f (cstn p r z c nf vf A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  have t "!nf vf. tri f (cstn p r z c nf vf A) Q" { assumption }
  unfold [tri_def]; intro
  have tt "tri f (cstn p r z c (nfl s) (vfl s) A) Q" { apply t }
  apply tri_at "f" "cstn p r z c (nfl s) (vfl s) A" "Q" >> { assumption | { unfold [cstn_def]; conjs >> { assumption | simp [] } } }
qed''')
    out.append('''theorem cn_know: !f p r z c nf vf A Q X. (!D E h. A D E h ==> (!q. h q < 256) ==> X) ==> (X ==> tri f (cstn p r z c nf vf A) Q) ==> tri f (cstn p r z c nf vf A) Q
proof
  intro
  have k "!D E h. A D E h ==> (!q. h q < 256) ==> X" { assumption }
  have t "X ==> tri f (cstn p r z c nf vf A) Q" { assumption }
  unfold [tri_def]; intro
  have a "cstn p r z c nf vf A s K D E" { assumption }
  unfold_at a [cstn_def, cst_def]
  have x "X" { apply k "D" "E" "memory s" >> { assumption | { apply fines_mem; assumption } } }
  have tt "tri f (cstn p r z c nf vf A) Q" { apply t; assumption }
  apply tri_at "f" "cstn p r z c nf vf A" "Q" >> { assumption | { unfold [cstn_def, cst_def]; conjs >> assumption } }
qed''')
    out += rules()
    return '\n\n'.join(out)
