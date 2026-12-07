import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'exec'))

from core import core
from lem import lemmas
from fin import finok
from ceq import ceqs
from lem2 import lemmas2, leafthm
from vec import vlemmas, vleaves
from leaves import leaves, definition
from run import qrun_thm
from ce import celist


def theory():
    parts = [core(), lemmas(), finok(), '\n\n'.join(ceqs()), lemmas2(), '\n\n'.join(vlemmas()), '\n\n'.join(vleaves())]
    for l in leaves():
        parts.append(definition(l))
        parts.append(leafthm(l))
    parts.append(qrun_thm())
    return '\n\n'.join(p.strip() for p in parts) + '\n'


def header(name):
    return 'vectors %s qrun [%s]' % (name, ', '.join(celist()))


if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'prover', 'theories', 'exec.thy')
    open(out, 'w').write(theory())
