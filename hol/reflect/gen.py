import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from syn import syntax
from summ import summaries
from state import regfile, rinit, chunkdefs
from exe import executor, stree, srun
from cstn import cstn
from sound import semantics, nextlemmas, steps, more_steps, forks, memlemmas, memsteps, mainproof, entry


def theory():
    parts = [syntax(), cstn(), summaries(), regfile(), rinit(), chunkdefs(), executor(), stree(), srun(), semantics(), nextlemmas(), steps(), more_steps(), forks(), memlemmas(), memsteps(), mainproof(), entry()]
    return '\n\n'.join(p.strip() for p in parts) + '\n'


if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'prover', 'theories', 'reflect.thy')
    open(out, 'w').write(theory())
