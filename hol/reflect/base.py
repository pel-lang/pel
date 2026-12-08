NR = 16
NC = 4
WORD = 1 << 64


def xs(f, n, sep=' '):
    return sep.join(f(i) for i in range(n))


def regs():
    return xs(lambda i: 'x%d t%d' % (i, i), NR)


def regs_typed():
    return xs(lambda i: '(x%d:num) (t%d:sx)' % (i, i), NR)


def chunks():
    return xs(lambda j: 'c%d b%d l%d q%d' % (j, j, j, j), NC)


def chunks_typed():
    return xs(lambda j: '(c%d:num) (b%d:sx) (l%d:sx) (q%d:sx)' % (j, j, j, j), NC)


def state():
    return '%s zk zt ck ct ngk ngt ovk ovt %s kn' % (regs(), chunks())


def state_typed():
    return '%s (zk:num) (zt:sx) (ck:num) (ct:sx) (ngk:num) (ngt:sx) (ovk:num) (ovt:sx) %s (kn:sx)' % (regs_typed(), chunks_typed())


def xvars():
    return xs(lambda i: 'x%d' % i, NR)


def tvars():
    return xs(lambda i: 't%d' % i, NR)


def chain(var, items, last):
    out = last
    for k, v in reversed(items):
        out = 'if %s = %s then %s else %s' % (var, k, v, out)
    return out
