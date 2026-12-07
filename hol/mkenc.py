import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'enc'))
from aenc import PRE, forms_by_ctor, trip_text
from encw import run

GROUPS = [
    ('enc_a', ['movw', 'addi', 'logi', 'bfm', 'extr', 'pcrel', 'logr', 'addr']),
    ('enc_b', ['addx', 'adc', 'ccmp', 'csel', 'dp1', 'dp2', 'dp3', 'bcond', 'bl', 'breg', 'cbr', 'tbr', 'ldlit', 'ldp']),
    ('enc_c', ['ldstu', 'ldst9', 'ldsr']),
]


def ctors():
    return [c for c, fs in forms_by_ctor()]


def main(out):
    for name, only in GROUPS:
        parts = [PRE] if name == 'enc_c' else []
        for ds, e in run(only):
            parts += ds + [e]
        for c, fs in forms_by_ctor():
            if fs[0]['name'] in only:
                parts.append(trip_text(c, fs))
        open(os.path.join(out, name + '.thy'), 'w').write('\n\n'.join(parts) + '\n')
    cs = ctors()
    st = 'theorem trip_ext: !x. awf x ==> decode (encode (Ext x)) = Ext x\nproof\n  apply ainstr_induct\n%s\nqed\n' % '\n'.join('  { intro; apply trip_%s >> assumption }' % c for c in cs)
    open(os.path.join(out, 'enc.thy'), 'w').write(st)


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'prover', 'theories'))
