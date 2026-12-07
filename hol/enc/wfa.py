KD = 'kd <= 1 \\/ kd = 2 /\\ sz <= 2 \\/ kd = 3 /\\ sz <= 1'
CND8 = 'cnd = 0 \\/ cnd = 1 \\/ cnd = 2 \\/ cnd = 3 \\/ cnd = 8 \\/ cnd = 9 \\/ cnd = 14 \\/ cnd = 15'
WFA = {
    'movw': ['~(opc = 1)', 'sf = 1 \\/ hw < 2', '~(sf = 1 /\\ opc = 2 /\\ hw = 0)'],
    'addi': ['~(sf = 1 /\\ s = 0 /\\ sh = 0)'],
    'logi': ['sf = 1 \\/ nb = 0', '~(is = 63)', 'nb = 1 \\/ ~(is = 31 \\/ is = 47 \\/ is = 55 \\/ is = 59 \\/ is = 61 \\/ is = 62)'],
    'bfm': ['~(opc = 3)', 'nn = sf', 'sf = 1 \\/ ir < 32 /\\ is < 32', '~(sf = 1 /\\ opc = 2 /\\ 64 * ir + is = 575)'],
    'extr': ['nn = sf', 'sf = 1 \\/ a < 32'],
    'pcrel': ['~(op = 0 /\\ lo = 0)'],
    'logr': ['sf = 1 \\/ a < 32', '~(sf = 1 /\\ t = 0 /\\ ng = 0 /\\ a = 0 /\\ ~(opc = 3))'],
    'addr': ['~(t = 3)', 'sf = 1 \\/ a < 32', '~(sf = 1 /\\ t = 0 /\\ a = 0 /\\ s = 0)', '~(sf = 1 /\\ t = 0 /\\ a = 0 /\\ op = 1 /\\ s = 1 /\\ d = 31)'],
    'addx': ['a <= 4'],
    'adc': [],
    'ccmp': [CND8],
    'csel': [CND8, '~(sf = 1 /\\ op = 0 /\\ o2 = 1 /\\ n + 128 * cnd + 2048 * m = 63647)', '~(sf = 1 /\\ op = 0 /\\ o2 = 1 /\\ n + 128 * cnd + 2048 * m = 63775)'],
    'dp1': ['opc <= 5', 'sf = 1 \\/ ~(opc = 3)'],
    'dp2': ['opc = 2 \\/ opc = 3 \\/ 8 <= opc /\\ opc <= 11', '~(sf = 1 /\\ opc = 2)'],
    'dp3': ['op = 0 \\/ sf = 1 /\\ (op = 1 \\/ op = 5 \\/ (op = 2 \\/ op = 6) /\\ o0 = 0 /\\ a = 31)', '~(sf = 1 /\\ op = 0 /\\ o0 = 0 /\\ a = 31)'],
    'bcond': ['cnd = 0 \\/ cnd = 8 \\/ cnd = 9 \\/ cnd = 14 \\/ cnd = 15'],
    'bl': [],
    'breg': ['op = 0 \\/ op = 2 /\\ ~(n = 30)'],
    'cbr': ['~(sf = 1 /\\ op = 0)'],
    'tbr': [],
    'ldstu': [KD, '~(sz = 3 /\\ kd <= 1 /\\ n = 31)'],
    'ldst9': ['~(sel = 2)', KD, 'sel = 0 \\/ ~(n = t) \\/ n = 31'],
    'ldsr': ['opt = 2 \\/ opt = 3 \\/ opt = 6 \\/ opt = 7', KD, '~(sz = 0 /\\ kd <= 1 /\\ opt = 3 /\\ sh = 0)', '~(sz = 3 /\\ kd <= 1 /\\ opt = 3 /\\ sh = 1)'],
    'ldlit': ['opc <= 2'],
    'ldp': ['1 <= sel /\\ sel <= 3', 'opc = 0 \\/ opc = 2 \\/ opc = 1 /\\ l = 1', '~(l = 1 /\\ t = u)', 'sel = 2 \\/ ~(t = n) /\\ ~(u = n) \\/ n = 31'],
}


def peval(e, env):
    k = e[0]
    if k == 'num':
        return e[1]
    if k == 'var':
        return env.get(e[1])
    if k in ('and', 'or'):
        a, b = peval(e[1], env), peval(e[2], env)
        if k == 'and':
            if a is False or b is False:
                return False
            return True if (a is True and b is True) else None
        if a is True or b is True:
            return True
        return False if (a is False and b is False) else None
    if k == 'not':
        a = peval(e[1], env)
        return None if a is None else (not a)
    a, b = peval(e[1], env), peval(e[2], env)
    if a is None or b is None:
        return None
    return {'=': a == b, '<': a < b, '<=': a <= b}[k]


def resid(e, env):
    k = e[0]
    if k in ('num', 'var'):
        if k == 'var' and e[1] in env:
            return ('num', env[e[1]])
        return e
    if k in ('and', 'or'):
        a, b = resid(e[1], env), resid(e[2], env)
        if k == 'and':
            if a is False or b is False:
                return False
            if a is True:
                return b
            if b is True:
                return a
            return ('and', a, b)
        if a is True or b is True:
            return True
        if a is False:
            return b
        if b is False:
            return a
        return ('or', a, b)
    if k == 'not':
        a = resid(e[1], env)
        if a in (True, False):
            return not a
        return ('not', a)
    a, b = resid(e[1], env), resid(e[2], env)
    if a[0] == 'num' and b[0] == 'num':
        return {'=': a[1] == b[1], '<': a[1] < b[1], '<=': a[1] <= b[1]}[k]
    return (k, a, b)
