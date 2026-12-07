import re

TOK = re.compile(r"\s*(/\\|\\/|<=|[()=<~+*]|[A-Za-z_][A-Za-z_0-9]*|\d+)")


def lex(s):
    out = []
    i = 0
    s = s.strip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            raise ValueError(s[i:])
        out.append(m.group(1))
        i = m.end()
    return out


class P:
    def __init__(self, s):
        self.t = lex(s)
        self.i = 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, x):
        if self.peek() == x:
            self.i += 1
            return True
        return False

    def need(self, x):
        assert self.eat(x), (x, self.t[self.i:])

    def disj(self):
        a = self.conj()
        if self.eat('\\/'):
            return ('or', a, self.disj())
        return a

    def conj(self):
        a = self.neg()
        if self.eat('/\\'):
            return ('and', a, self.conj())
        return a

    def neg(self):
        if self.eat('~'):
            return ('not', self.neg())
        return self.cmp()

    def cmp(self):
        a = self.sum()
        for op in ('=', '<=', '<'):
            if self.eat(op):
                return (op, a, self.sum())
        return a

    def sum(self):
        a = self.prod()
        while self.eat('+'):
            a = ('+', a, self.prod())
        return a

    def prod(self):
        a = self.app()
        while self.eat('*'):
            a = ('*', a, self.app())
        return a

    def app(self):
        x = self.peek()
        if x in ('DIV', 'MOD'):
            self.i += 1
            a = self.atom()
            b = self.atom()
            return (x, a, b)
        return self.atom()

    def atom(self):
        x = self.peek()
        if self.eat('('):
            a = self.disj()
            self.need(')')
            return a
        self.i += 1
        if x.isdigit():
            return ('num', int(x))
        return ('var', x)


def parse(s):
    p = P(s)
    a = p.disj()
    assert p.peek() is None, p.t[p.i:]
    return a


def show(e):
    k = e[0]
    if k == 'num':
        return str(e[1])
    if k == 'var':
        return e[1]
    if k in ('DIV', 'MOD'):
        return '%s %s %s' % (k, atom(e[1]), atom(e[2]))
    if k == 'not':
        return '~%s' % atom(e[1])
    if k == 'and':
        return '%s /\\ %s' % (show(e[1]), show(e[2]))
    if k == 'or':
        return '(%s \\/ %s)' % (show(e[1]), show(e[2]))
    return '%s %s %s' % (atom(e[1]), k, atom(e[2]))


def atom(e):
    s = show(e)
    return s if e[0] in ('num', 'var') else '(' + s + ')'
