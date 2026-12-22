from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

SYMS = ['<==>', '==>', '=>', '==', '!=', '<=', '>=', '<<', '>>', '&&', '||', '..', '::', '->']
ENDS = ['{', ';', '=', 'requires', 'ensures', 'invariant', 'decreases', 'loop', 'within', 'reads', 'writes', 'waits', 'throughout', 'nonnull', 'free', 'may', 'using']
LEVELS = [['||'], ['&&'], ['==', '!=', '<=', '>=', '<', '>'], ['|'], ['^'], ['&'], ['<<', '>>'], ['+', '-'], ['*', '/', '%']]
WORDS = {'DIFF': '-', 'DIV': '/', 'MOD': '%', 'BAND': '&', 'BOR': '|', 'BXOR': '^'}
INFIX = {'/\\': '&&', '\\/': '||', '==>': '==>', '<=>': '<==>', '=': '==', '<': '<', '<=': '<=', '+': '+', '*': '*'}
METHODS = {'push': '#sq_push', 'concat': '#sq_cat', 'sub': '#sq_sub', 'put': '#put'}
NAMES = {'Set_empty': '#set_empty', 'Set_of': '#set_of', 'Map_empty': '#map_empty', 'Seq_empty': '#nil', 'f64_add': '#fadd', 'f64_mul': '#fmul'}
SAME = {'gs_push': 'sq_push', 'gs_cat': 'sq_cat', 'gs_sub': 'sq_sub', 'GNil': 'nil'}
BACK = {'set_in': ('contains', 2), 'set_insert': ('insert', 2), 'set_remove': ('remove', 2), 'map_remove': ('remove', 2), 'set_union': ('union', 2), 'set_inter': ('inter', 2), 'set_diff': ('diff', 2), 'set_subset': ('subset', 2), 'map_get': ('get', 2), 'map_set': ('set', 3), 'map_dom': ('dom', 1), 'sq_gseq': ('to_seq', 1)}


class No(Exception):
    pass


def literal_bytes(text):
    out = []
    i = 0
    while i < len(text):
        c = text[i]
        i += 1
        if c != '\\':
            out.extend(c.encode())
            continue
        if i >= len(text):
            raise No('a byte string ends after a backslash')
        e = text[i]
        i += 1
        if e == 'x':
            if not re.fullmatch(r'[0-9a-fA-F]{2}', text[i:i + 2]):
                raise No('two hex digits after \\x')
            out.append(int(text[i:i + 2], 16))
            i += 2
        elif e in 'nrt0\\"':
            out.append({'n': 10, 'r': 13, 't': 9, '0': 0, '\\': 92, '"': 34}[e])
        else:
            raise No('unknown escape in a byte string')
    return out


def lex(src):
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
        elif src.startswith('//', i):
            while i < n and src[i] != '\n':
                i += 1
        elif c.isdigit():
            j = i
            while j < n and (src[j].isalnum() or src[j] == '_'):
                j += 1
            text = src[i:j].replace('_', '')
            out.append(('num', int(text, 16) if text.startswith('0x') else int(re.match(r'\d+', text).group(0))))
            i = j
        elif c.isalpha() or c == '_':
            j = i
            while j < n and (src[j].isalnum() or src[j] == '_'):
                j += 1
            name = src[i:j]
            if name in ('pel__entry_cursor', 'pel__outside') or re.match(
                    r'pel__(?:record|field|view|own|len|new|give|made|cap|used|allocated|lend|move|make|receive|origin|outcome|arguments|cleanup|loan)_', name):
                raise No('reserved ownership name')
            out.append(('id', name))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append(('str', src[i + 1:j]))
            i = j + 1
        elif c == "'":
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == '_'):
                j += 1
            if j < n and src[j] == "'":
                out.append(('num', ord(src[i + 1])))
                i = j + 1
            else:
                out.append(('life', src[i:j]))
                i = j
        else:
            for s in SYMS:
                if src.startswith(s, i):
                    out.append(('sym', s))
                    i += len(s)
                    break
            else:
                out.append(('sym', c))
                i += 1
    return out


class Source:
    def __init__(self, toks, consts, structs, types=None):
        self.types = types or {}
        self.t = toks
        self.p = 0
        self.consts = consts
        self.structs = structs

    def peek(self, k=0):
        return self.t[self.p + k] if self.p + k < len(self.t) else ('end', '')

    def at(self, text):
        k, v = self.peek()
        return k in ('id', 'sym') and v == text

    def eat(self, text):
        if self.at(text):
            self.p += 1
            return True
        return False

    def need(self, text):
        if not self.eat(text):
            raise No('expected %s at %s' % (text, self.peek()[1]))

    def name(self):
        k, v = self.peek()
        if k != 'id':
            raise No('expected a name at %s' % (v,))
        self.p += 1
        return v

    def dotted(self):
        x = self.name()
        while self.at('.') and self.peek(1)[0] == 'id' and self.peek(1)[1] != 'len':
            self.p += 1
            x += '.' + self.name()
        return x

    def list(self, close, item):
        out = []
        while not self.eat(close):
            out.append(item())
            if not self.eat(','):
                self.need(close)
                break
        return out

    def type(self):
        depth, out = 0, []
        while True:
            k, v = self.peek()
            if k == 'end':
                break
            if depth == 0 and k == 'sym' and v in (',', ')', '{', ';', '='):
                break
            if depth == 0 and k == 'id' and v in ENDS:
                break
            if k == 'sym' and v in ('(', '[', '<'):
                depth += 1
            if k == 'sym' and v in (')', ']', '>'):
                depth -= 1
            if k == 'sym' and v == '>>':
                depth -= 2
            out.append(str(self.types.get(v, v)))
            self.p += 1
        return ' '.join(out)

    def expr(self):
        for word in ('forall', 'exists', 'choose'):
            if self.at(word):
                self.p += 1
                x = self.name()
                if word == 'choose' or self.at(':'):
                    self.need(':')
                    ty = self.type_until_colon()
                    self.need(':')
                    return ('tquant', word, x, ty, self.expr())
                self.need('in')
                lo = self.binary(3)
                self.need('..')
                hi = self.binary(3)
                self.need(':')
                return ('quant', word == 'forall', x, lo, hi, self.expr())
        left = self.binary(0)
        for op in ('<==>', '==>'):
            if self.eat(op):
                return ('bin', op, left, self.expr())
        return left

    def type_until_colon(self):
        depth, out = 0, []
        while not (depth == 0 and self.at(':')):
            k, v = self.peek()
            if k == 'end':
                raise No('a type')
            depth += v in ('(', '[', '<')
            depth -= v in (')', ']', '>')
            depth -= 2 * (v == '>>')
            out.append(str(self.types.get(v, v)))
            self.p += 1
        return ''.join(out)

    def binary(self, level):
        if level == len(LEVELS):
            return self.cast()
        left = self.binary(level + 1)
        while True:
            op = next((o for o in LEVELS[level] if self.at(o)), None)
            if op is None:
                return left
            self.p += 1
            quantified = level < 2 and (self.at('forall') or self.at('exists'))
            right = self.expr() if quantified else self.binary(level + 1)
            left = ('bin', op, left, right)
            if level == 2:
                return left

    def cast(self):
        e = self.unary()
        while self.eat('as'):
            ty = self.name()
            ty = self.types.get(ty, ty)
            if self.eat('!'):
                ty += '!'
            e = ('cast', e, ty)
        return e

    def unary(self):
        if self.eat('!'):
            return ('not', self.unary())
        if self.eat('-'):
            return ('neg', self.unary())
        if self.eat('*'):
            return self.unary()
        e = self.primary()
        while True:
            if self.eat('['):
                start = self.p
                try:
                    lo = self.binary(3)
                    if self.eat('..'):
                        hi = self.binary(3)
                        self.need(']')
                        e = ('call', '#sq_sub', [e, lo, hi])
                        continue
                except No:
                    pass
                self.p = start
                i = self.expr()
                self.need(']')
                e = ('idx', e, i)
            elif self.eat('.'):
                m = self.name()
                if m == 'len' and self.at('('):
                    self.need('(')
                    self.need(')')
                    e = ('len', e)
                elif self.at('('):
                    self.need('(')
                    args = [e] + self.list(')', self.expr)
                    e = ('call', METHODS.get(m, '#m.' + m), args)
                elif e[0] in ('var', 'old'):
                    e = (e[0], e[1] + '.' + m)
                elif e[0] == 'idx' and e[1][0] in ('var', 'old'):
                    e = ('idx', (e[1][0], e[1][1] + '.' + m), e[2])
                else:
                    raise No('a field of something that is not a name')
            else:
                return e

    def layout(self):
        self.need('layout')
        packed = self.eat('packed')
        name = self.name()

        def length():
            n = fold(self.expr())
            if n is None or not 0 < n < 2**64:
                raise No('expected a positive constant in layout ' + name)
            return n

        requested = None
        if self.eat('align'):
            self.need('(')
            requested = length()
            self.need(')')
            if packed or requested.bit_count() != 1:
                raise No('invalid alignment on ' + name)
        discr = None
        if self.eat('tagged'):
            self.need('(')
            discr = self.name()
            self.need(')')
        tags = set()
        self.need('{')
        offset, alignment = 0, 1
        fields = {}

        def field():
            nonlocal offset, alignment
            key = self.name()
            if key == discr or key in fields:
                raise No('duplicate field ' + name + '.' + key)
            self.need(':')
            array = self.eat('[')
            ty = self.name()
            match = re.fullmatch(r'[iu](16|32|64)(le|be)?', ty) if not ty.startswith('i64') else None
            nested = self.consts.get(('layout', ty))
            if match:
                unit = int(match[1]) // 8
            elif ty in ('u8', 'i8', 'usize'):
                unit = 8 if ty == 'usize' else 1
            elif nested is not None and name != ty:
                unit = nested['size']
            else:
                raise No('unknown field type ' + ty)
            count = None
            if array:
                self.need(';')
                count = length()
                self.need(']')
            if not packed:
                align = nested['align'] if nested is not None else unit
                offset += -offset % align
                alignment = max(alignment, align)
            width = unit * (count or 1)
            order = 'layout' if nested is not None else 'byte' if unit == 1 else 'big' if ty.endswith('be') else 'little'
            fields[key] = dict(name=key, type=ty, offset=offset, bytes=width, stride=unit, count=count, order=order)
            if discr is None:
                offset += width
            else:
                self.need('=')
                tag = fold(self.expr())
                if tag is None or not 0 <= tag <= 255 or tag in tags:
                    raise No('invalid tag in ' + name)
                tags.add(tag)
                fields[key]['tag'] = tag

        self.list('}', field)
        if not fields or requested is not None and alignment > requested:
            raise No('invalid fields or alignment on ' + name)
        if discr is not None:
            offset = alignment + max(f['bytes'] for f in fields.values())
            for f in fields.values():
                f['offset'] = alignment
            fields = {discr: dict(name=discr, type='u8', offset=0, bytes=1, stride=1, count=None, order='byte'), **fields}
        alignment = requested or alignment
        size = offset + (-offset % alignment)
        if size >= 2**64:
            raise No('layout overflows the address space')
        result = dict(name=name, fields=list(fields.values()), size=size, packed=packed, align=alignment)
        if discr is not None:
            result['discriminator'] = discr
        return result

    def layout_member(self, record, op):
        self.need('(')
        if op in ('size', 'align'):
            self.need(')')
            return ('num', record[op])
        if op in ('read', 'updated', 'initialized'):
            data = self.expr()
            self.need(',')
            pos = self.expr()
            self.need(',')
        fields = []
        while True:
            name = self.name()
            field = next((f for f in record['fields'] if f['name'] == name), None)
            if field is None:
                raise No('unknown field ' + record['name'] + '.' + name)
            fields.append(field)
            if not self.eat('.'):
                break
            record = self.consts.get(('layout', field['type']))
            if record is None:
                raise No('scalar field cannot be qualified')
        offset = sum(f['offset'] for f in fields)
        if op == 'tag':
            self.need(')')
            if 'tag' not in field:
                raise No('not a variant')
            return ('num', field['tag'])
        if op in ('offset', 'width', 'stride', 'count'):
            self.need(')')
            value = offset if op == 'offset' else field['bytes' if op == 'width' else op]
            return ('num', 1 if value is None else value)
        if op == 'initialized' and ('tag' not in field or field['count'] is not None):
            raise No('expected a scalar variant')
        if op != 'read' and record.get('discriminator') == field['name']:
            raise No('cannot write a discriminant')
        if op not in ('read', 'updated', 'initialized'):
            raise No('unexpected layout operation in a contract')
        if field['order'] == 'layout':
            raise No('a layout access needs a scalar field')
        step = field['stride']
        for level in fields:
            if level['count'] is not None:
                self.need(',')
                index = self.expr()
                if level['stride'] > 1:
                    index = ('bin', '*', index, ('num', level['stride']))
                pos = index if pos == ('num', 0) else ('bin', '+', pos, index)

        def advance(base, delta):
            if delta == 0:
                return base
            if base[0] == 'num':
                return ('num', base[1] + delta)
            return ('bin', '+', base, ('num', delta))

        tag_at = advance(pos, offset - field['offset'])
        origin = advance(pos, offset)
        positions = [advance(origin, j) for j in range(step)]
        significant = positions if field['order'] == 'big' else positions[::-1]
        signed = field['type'].startswith('i')
        if op == 'read':
            self.need(')')
            value = ('idx', data, significant[0])
            for byte in significant[1:]:
                value = ('bin', '+', ('bin', '*', value, ('num', 256)), ('idx', data, byte))
            return ('cast', value, 'i' + str(8 * step)) if signed else value
        self.need(',')
        value = self.expr()
        self.need(')')
        if signed:
            value = ('cast', value, 'u' + str(8 * step))
        for pos in positions:
            divisor = 256 ** (step - significant.index(pos) - 1)
            part = value if divisor == 1 else ('bin', '/', value, ('num', divisor))
            data = ('call', '#put', [data, pos, ('cast', part, 'u8')])
        if op == 'initialized':
            data = ('call', '#put', [data, tag_at, ('cast', ('num', field['tag']), 'u8')])
        return data

    def primary(self):
        k, v = self.peek()
        if k == 'num':
            self.p += 1
            return ('num', v)
        if self.eat('true'):
            return ('bool', True)
        if self.eat('false'):
            return ('bool', False)
        if self.eat('('):
            e = self.expr()
            self.need(')')
            return e
        if (k, v) == ('id', 'b') and self.peek(1)[0] == 'str':
            text = self.peek(1)[1]
            self.p += 2
            e = ('call', '#nil', [])
            for byte in literal_bytes(text):
                e = ('call', '#sq_push', [e, ('num', byte)])
            return e
        if self.eat('['):
            self.need(']')
            return ('call', '#nil', [])
        if self.eat('|'):
            names = self.list('|', self.name)
            return ('lam', names, self.expr())
        if self.eat('&'):
            self.eat('mut')
            return ('var', self.dotted())
        if self.eat('old'):
            self.need('(')
            self.eat('*')
            x = self.dotted()
            self.need(')')
            return ('old', x)
        if self.eat('if'):
            c = self.expr()
            self.need('{')
            a = self.expr()
            self.need('}')
            self.need('else')
            if self.at('if'):
                b = self.primary()
            else:
                self.need('{')
                b = self.expr()
                self.need('}')
            return ('if', c, a, b)
        if self.eat('match'):
            scrut = self.expr()
            self.need('{')

            def bind():
                x = self.name()
                if not (self.at('{') and x in self.structs):
                    return x
                self.need('{')
                fields = {}
                while not self.eat('}'):
                    if not self.eat('..'):
                        f = self.name()
                        to = self.name() if self.eat(':') else f
                        fields[to] = f
                    self.eat(',')
                return fields

            def arm():
                v = self.name()
                while self.eat('::'):
                    v = self.name()
                names = []
                if self.eat('('):
                    names = self.list(')', bind)
                self.need('=>')
                return (v, names, self.expr())
            return ('match', scrut, self.list('}', arm))
        name = self.name()
        while self.at('::') and self.peek(1)[0] == 'id' and self.peek(2) == ('sym', '::'):
            self.p += 1
            name += '::' + self.name()
        if self.eat('::'):
            variant = self.name()
            name = self.types.get(name, name)
            widths = {'u8': 1, 'u16': 2, 'u32': 4, 'u64': 8, 'usize': 8}
            if name in widths:
                if variant not in ('size', 'align', 'max'):
                    raise No('unknown scalar layout operation ' + name + '::' + variant)
                self.need('(')
                self.need(')')
                value = (1 << (8 * widths[name])) - 1 if variant == 'max' else widths[name]
                return ('num', value)
            if ('layout', name) in self.consts:
                return self.layout_member(self.consts[('layout', name)], variant)
            args = self.list(')', self.expr) if self.eat('(') else []
            return ('call', name + '_' + variant, args)
        if self.eat('('):
            return ('call', name, self.list(')', self.expr))
        if self.at('{') and name in self.structs:
            raise No('a struct value')
        if name in self.consts:
            return ('num', self.consts[name])
        return ('var', name)


def fold(e):
    if e[0] == 'num':
        return e[1]
    if e[0] == 'bin':
        a, b = fold(e[2]), fold(e[3])
        if a is None or b is None:
            return None
        op = e[1]
        if op == '+':
            return a + b
        if op == '-' and a >= b:
            return a - b
        if op == '*':
            return a * b
        if op == '/' and b:
            return a // b
        if op == '%' and b:
            return a % b
        if op == '<<':
            return a << b
        if op == '>>':
            return a >> b
        if op == '&':
            return a & b
        if op == '|':
            return a | b
        if op == '^':
            return a ^ b
    return None


def shapes(toks, structs, enums):
    i = 0
    while i + 2 < len(toks):
        if toks[i][0] == 'id' and toks[i][1] in ('struct', 'enum', 'type') and toks[i + 1][0] == 'id' and toks[i + 2][1] in ('{', '<'):
            kind, name = toks[i][1], toks[i + 1][1]
            j = i + 2
            while toks[j] != ('sym', '{'):
                j += 1
            j, depth, parts, cur = j + 1, 0, [], []
            while j < len(toks) and not (depth == 0 and toks[j] == ('sym', '}')):
                v = toks[j][1]
                if depth == 0 and toks[j] == ('sym', ','):
                    parts.append(cur)
                    cur = []
                else:
                    depth += v in ('(', '[', '<', '{')
                    depth -= v in (')', ']', '>', '}')
                    cur.append(toks[j])
                j += 1
            if cur:
                parts.append(cur)
            if kind == 'struct':
                structs[name] = [(p[0][1], ''.join(str(t[1]) for t in p[2:])) for p in parts if len(p) > 2]
            else:
                enums[name] = [(p[0][1], payload(p[2:-1])) for p in parts]
            i = j
        i += 1


def payload(toks):
    out, cur, depth = [], [], 0
    for t in toks:
        if depth == 0 and t == ('sym', ','):
            out.append(''.join(str(x[1]) for x in cur))
            cur = []
        else:
            depth += t[1] in ('(', '[', '<')
            depth -= t[1] in (')', ']', '>')
            cur.append(t)
    if cur:
        out.append(''.join(str(x[1]) for x in cur))
    return out


def named(ty):
    words = [w for w in re.findall(r"'?[A-Za-z_][A-Za-z_0-9]*", ty or '') if not w.startswith("'") and w != 'mut']
    return words[0] if words else ''


def leaves(name, structs):
    out = []
    for f, ty in structs.get(name, []):
        if '[' in ty:
            continue
        if named(ty) in structs:
            out += [(f + '.' + g, t) for g, t in leaves(named(ty), structs)]
        else:
            out.append((f, ty))
    return out


def type_of(path, ctx):
    parts = path.split('.')
    ty = ctx['types'].get(parts[0])
    for f in parts[1:]:
        ty = dict(ctx['structs'].get(named(ty), [])).get(f)
        if ty is None:
            return None
    return ty


LIMITS = {'bool': 2, 'u8': 1 << 8, 'u16': 1 << 16, 'u32': 1 << 32}


def rename(e, names):
    if isinstance(e, list):
        return [rename(x, names) for x in e]
    if not isinstance(e, tuple):
        return e
    if e and e[0] in ('var', 'old') and isinstance(e[1], str):
        head, _, rest = e[1].partition('.')
        if head in names:
            return (e[0], names[head] + ('.' + rest if rest else ''))
        return e
    return tuple(rename(x, names) for x in e)


SPECS = {}


def declarations(all_tokens, structs):
    pending = []
    for toks in all_tokens:
        for i, token in enumerate(toks[:-2]):
            if toks[i + 1][0] == 'id' and (
                    token == ('id', 'layout') or token == ('id', 'const') and toks[i + 2] == ('sym', ':')):
                pending.append((toks, i))
    consts = {}
    while pending:
        again = []
        error = None
        for toks, i in pending:
            s = Source(toks, consts, structs)
            s.p = i
            try:
                if s.at('layout'):
                    value = s.layout()
                    key = ('layout', value['name'])
                else:
                    s.need('const')
                    key = s.name()
                    s.need(':')
                    s.type()
                    if not s.eat('='):
                        continue
                    value = fold(s.expr())
                    if value is None:
                        again.append((toks, i))
                        continue
            except No as e:
                if toks[i] == ('id', 'layout'):
                    error = e
                again.append((toks, i))
                continue
            if key in consts and consts[key] != value and isinstance(key, tuple):
                raise No('inconsistent layout ' + key[1])
            consts[key] = value
        if len(again) == len(pending):
            if error is not None:
                raise error
            break
        pending = again
    return consts


def layout_manifest(text):
    definitions = declarations([lex(text)], {})
    names = sorted(k for k in definitions if isinstance(k, tuple))
    layouts = [definitions[k] for k in names]
    schema = 'pel-layout-2' if any('discriminator' in layout for layout in layouts) else 'pel-layout-1'
    return dict(schema=schema, layouts=layouts)


def read_source(texts, bodies=None):
    structs, enums, fns = {}, {}, {}
    all_tokens = [lex(text) for text in texts]
    for toks in all_tokens:
        shapes(toks, structs, enums)
    consts = declarations(all_tokens, structs)
    for toks in all_tokens:
        s = Source(toks, consts, structs)
        while s.p < len(toks):
            if s.at('const') and s.peek(1)[0] == 'id' and s.peek(2) == ('sym', ':'):
                s.p += 1
                name = s.name()
                s.need(':')
                s.type()
                if s.eat('='):
                    try:
                        v = fold(s.expr())
                        if v is not None:
                            consts[name] = v
                    except No:
                        pass
                continue
            if s.at('fn') and s.peek(1)[0] == 'id' and s.peek(2)[1] in ('(', '<'):
                kinds = []
                k = s.p - 1
                while k >= 0 and toks[k][0] == 'id' and toks[k][1] in ('pub', 'trust', 'spec', 'proof', 'ghost', 'open', 'opaque', 'extern', 'view'):
                    kinds.append(toks[k][1])
                    k -= 1
                s.p += 1
                name = s.name()
                start = s.p
                if 'spec' in kinds:
                    try:
                        f = header(s)
                        s.need('{')
                        f['body'] = s.expr()
                        s.need('}')
                    except No as e:
                        f = {'error': str(e)}
                        s.p = start
                    SPECS.setdefault(id(fns), {})[name] = f
                    continue
                try:
                    f = header(s, 'view' in kinds)
                    f['kinds'] = kinds
                    if 'spec' not in kinds and 'proof' not in kinds:
                        if bodies is not None:
                            params = []
                            formal = Source(toks, consts, structs)
                            formal.p = start
                            if formal.eat('<') and formal.peek()[0] == 'id':
                                params = formal.list('>', formal.name)
                                f['template'] = (params, toks[start:s.p], consts)
                            if s.at('{'):
                                bodies[name] = (params, body_tokens(toks, s.p))
                        stated = lambda g: 'error' in g or g['requires'] or g['ensures']
                        if name not in fns or (stated(f) and not ('trust' in kinds and stated(fns[name]))):
                            fns[name] = f
                except No as e:
                    if 'spec' not in kinds and 'proof' not in kinds:
                        fns.setdefault(name, {'error': str(e), 'kinds': kinds})
                    s.p = start
                continue
            s.p += 1
    return fns, structs, enums


def kept_spare(data, size):
    i = ('var', 'pel__outside')
    same = ('bin', '==', ('idx', ('var', data), i), ('idx', ('old', data), i))
    return ('quant', True, i[1], size, ('len', ('var', data)), same)


def owner_records(structs, params, requires, ensures, arenas, spare):
    tags = {'own[u8]': 'b', 'own[u64]': 'w', 'usize': 'n', 'u64': 'u'}
    before, after, flat, fields = [], [], [], {}
    for pos, (arg, ty) in enumerate(params):
        ref = re.fullmatch(r'&mut(\w+)', ty.replace(' ', ''))
        arena = re.fullmatch(r'&mutarena\[(u8|u64)\]', ty.replace(' ', ''))
        name = ref[1] if ref else None
        if arena:
            name = 'PelArena' + arena[1].upper()
            if name in structs:
                raise No('arena name collides with record ' + name)
            parts = [('storage', 'own[' + arena[1] + ']')]
        else:
            parts = structs.get(name, [])
        if not any(t.startswith('own[') for _, t in parts):
            flat.append((arg, ty))
            continue
        if any(t not in tags for _, t in parts) or len(set(f for f, _ in parts)) != len(parts):
            raise No('invalid owner record ' + name)
        n = sum(3 if t.startswith('own[') else 1 for _, t in parts)
        hdr = f'pel__record_{n}_{pos}_{len(name)}_{name}'
        hdr += ''.join(f'_{tags[t]}_{len(f)}_{f}' for f, t in parts)
        flat.append((hdr, '& mut [ u64 ]'))
        before.append(('bin', '==', ('len', ('var', hdr)), ('num', n)))
        slot = 0
        for part, t in parts:
            key = arg if arena else arg + '.' + part
            if key in fields:
                raise No('duplicate owner field ' + key)
            if not t.startswith('own['):
                fields[key] = (hdr, slot, None)
                slot += 1
                continue
            data = f'pel__field_{slot}_{pos}_{part}'
            flat.append((data, '& mut [ ' + t[4:-1] + ' ]'))
            fields[key] = (hdr, slot, data)
            if arena:
                arenas[key] = (hdr, data)
            ptr, size, cap = [('idx', ('var', hdr), ('num', slot + i)) for i in range(3)]
            if not arena:
                spare.append((data, size))
            bound = ('bin', '<=', size, cap)
            before.extend([('bin', '==', cap, ('len', ('var', data))), bound])
            for cell in (ptr, cap):
                after.append(('bin', '==', cell, ('idx', ('old', hdr), cell[2])))
            after.append(bound)
            slot += 3
    if not fields:
        return params, requires, ensures

    def resolve(e):
        return isinstance(e, tuple) and len(e) == 2 and e[0] in ('var', 'old') and e[1] in fields

    def lower(e, post):
        if isinstance(e, list):
            return [lower(x, post) for x in e]
        if not isinstance(e, tuple) or not e:
            return e
        size = e[0] == 'len' and resolve(e[1])
        index = e[0] == 'idx' and resolve(e[1])
        cap = e[0] == 'call' and e[1] == '#m.capacity' and len(e[2]) == 1 and resolve(e[2][0])
        if e[0] == 'call' and e[1] == '#m.keeps_spare':
            if len(e[2]) != 1 or not resolve(e[2][0]) or not post:
                raise No('expected an output buffer field')
            when, name = e[2][0]
            hdr, slot, data = fields[name]
            if not data or name in arenas or when != 'var':
                raise No('expected an output buffer field')
            return kept_spare(data, ('idx', ('var', hdr), ('num', slot + 1)))
        if e[0] == 'call' and e[1] == '#m.seq' and len(e[2]) == 1 and resolve(e[2][0]):
            when, name = e[2][0]
            hdr, slot, data = fields[name]
            if not data or name in arenas:
                raise No('expected an owned buffer field')
            size = ('idx', (when, hdr), ('num', slot + 1))
            return ('call', '#sq_sub', [(when, data), ('num', 0), size])
        if size or index or cap or resolve(e):
            when, name = e[2][0] if cap else e[1] if size or index else e
            hdr, slot, data = fields[name]
            if bool(data) != bool(size or index or cap):
                raise No('invalid use of owner field ' + name)
            if index:
                return ('idx', (when, data), lower(e[2], post))
            return ('idx', (when, hdr), ('num', slot + (2 if cap else 1 if size else 0)))
        return tuple(lower(x, post) for x in e)
    return flat, before + lower(requires, False), lower(ensures, True) + after


def loan_header(params, result, requires, ensures, extra, measure, formals, fallible=False):
    def shape(ty):
        m = re.fullmatch(r"&\s*('\w+)?\s*(mut\s+)?\[\s*(\w+)\s*\]", ty)
        if not m or m[3] not in {'u8', 'u64'} | formals:
            raise No('invalid returned slice type')
        return m[1], bool(m[2]), m[3]

    name, ty = result
    lifetime, unique, elem = shape(ty)
    candidates = []
    for pos, (label, arg) in enumerate(params):
        if name == label:
            raise No('duplicate returned slice name')
        if arg == 'usize':
            continue
        region, write, kind = shape(arg)
        if not lifetime or region == lifetime:
            candidates.append((pos, label, write, kind))
    if len(candidates) != 1:
        raise No('the returned slice must identify one source')
    pos, src, write, kind = candidates[0]
    if unique and not write or elem != kind or mentions([requires, extra, measure], name):
        raise No('invalid source, permission or scope of a returned slice')
    access = 'mut' if unique else 'ref'
    slot = ('var', 'pel__loan_%d_%s' % (pos, 'try' + access if fallible else access))
    count = ('idx', slot, ('num', 0))
    returned = ('var', name)
    offset = ('call', '#m.value', [returned]) if fallible else returned
    ok = ('call', '#m.is_ok', [returned])

    def transform(e):
        if isinstance(e, list):
            return [transform(v) for v in e]
        if not isinstance(e, tuple):
            return e
        if e == ('len', returned):
            return count
        if e == ('call', '#m.offset', [returned]):
            return offset
        if fallible and e in (ok, ('call', '#m.error', [returned])):
            return e
        if e in (returned, ('old', name)):
            raise No('a returned slice is observed through offset and length')
        return tuple(transform(v) for v in e)
    ensures = transform(ensures)
    inside = ('bin', '<=', ('bin', '+', offset, count), ('len', ('var', src)))
    if fallible:
        ensures.append(('bin', '==>', ok, inside))
        ensures.append(('bin', '==>', ('not', ok), ('bin', '==', count, ('num', 0))))
    else:
        ensures.append(inside)
    params.append((slot[1], '& mut [ u64 ]'))
    requires.append(('bin', '==', ('len', slot), ('num', 1)))
    return (name, 'usize'), ensures


def header(s, view=False):
    formals = set()
    if s.eat('<'):
        depth = 1
        while depth > 0:
            if depth == 1 and s.peek()[0] == 'id' and s.peek()[1] not in s.types:
                formals.add(s.peek()[1])
            if s.peek()[0] == 'end':
                raise No('unterminated parameter list')
            depth += s.at('<')
            depth -= s.at('>')
            depth -= 2 * s.at('>>')
            s.p += 1
    s.need('(')

    def param():
        s.eat('mut')
        x = s.name()
        s.need(':')
        return (x, s.type())
    params = s.list(')', param)
    result = None
    if s.eat('->'):
        if s.eat('('):
            x = s.name()
            s.need(':')
            ty = s.type()
            s.need(')')
            result = (x, ty)
        else:
            result = ('', s.type())
    requires, ensures, extra, measure = [], [], [], None
    marks = []
    named = set()
    scope = None
    while True:
        if s.at('requires') or s.at('ensures'):
            into = requires if s.at('requires') else ensures
            s.p += 1
            while True:
                if s.peek()[0] == 'id' and s.peek(1) == ('sym', ':'):
                    s.p += 2
                into.append(s.expr())
                more = s.eat(',')
                if not more or any(s.at(d) for d in ENDS):
                    break
        elif s.eat('using'):
            if scope is not None:
                raise No('repeated proof scope')
            s.need('(')
            scope = s.list(')', s.name)
            if len(set(scope)) != len(scope):
                raise No('repeated proof input')
        elif s.eat('decreases'):
            measure = s.expr()
            s.eat(',')
        elif s.eat('writes'):
            if s.eat('stderr'):
                extra.append(('sys',))
            elif s.at('file') or s.at('any'):
                extra.append(file_view(s, 4))
            else:
                named.add('write')
            s.eat(',')
            extra.append(('writes',))
        elif s.eat('nonnull'):
            extra.append(('nonnull', s.name()))
            s.eat(',')
        elif s.eat('throughout'):
            predicate = s.name()
            s.need('(')
            first = s.name()
            s.need(',')
            second = s.name()
            s.need(')')
            extra.append(('throughout', predicate, first, second))
            s.eat(',')
        elif s.eat('waits'):
            s.need('as')
            extra.append(('view', s.name(), 9, ('num', 0)))
            s.eat(',')
        elif s.at('views') and s.peek(1) in [('id', w) for w in VIEWED]:
            off = VIEWED[s.peek(1)[1]]
            s.p += 2
            s.need('as')
            extra.append(('view', s.name(), off, ('all',)))
            s.eat(',')
        elif (s.at('opens') or s.at('closes') or s.at('stats') or s.at('truncates')) and s.peek(1) in (('id', 'file'), ('id', 'any')):
            off = {'opens': 5, 'closes': 6, 'stats': 7, 'truncates': 8}[s.peek()[1]]
            s.p += 1
            extra.append(file_view(s, off))
            s.eat(',')
        elif s.at('may') and s.peek(1) == ('id', 'not') and s.peek(2) == ('id', 'return'):
            s.p += 3
            s.eat(',')
            extra.append(('open',))
        elif s.at('reads') and s.peek(1) != ('id', 'at'):
            s.p += 1
            if s.at('file') or s.at('any'):
                extra.append(file_view(s, 3))
            else:
                named.add('read')
            s.eat(',')
            extra.append(('reads', None, None))
        elif s.at('reads'):
            named.add('read')
            s.p += 1
            s.need('at')
            s.need('most')
            times = s.expr()
            if not s.eat('time'):
                s.need('times')
            s.need(',')
            s.need('at')
            s.need('most')
            size = s.expr()
            s.need('bytes')
            s.eat(',')
            extra.append(('reads', times, size))
        elif s.at('free') and s.peek(1)[0] == 'id':
            s.p += 1
            while True:
                name = s.name()
                start = None
                if s.eat('['):
                    start = s.expr()
                    s.need('..')
                    s.need(']')
                marks.append((name, start))
                if not s.eat(',') or s.peek()[0] != 'id' or s.peek()[1] in ENDS:
                    break
        elif s.at('within'):
            s.p += 1
            extra.append(('within', s.expr()))
            s.need('steps')
            s.eat(',')
        else:
            break
    arenas = {}
    spare = []
    params, requires, ensures = owner_records(s.structs, params, requires, ensures, arenas, spare)
    owners = [(i, x, m[1]) for i, (x, ty) in enumerate(params) if (m := re.fullmatch(r'&mutown\[(u8|u64)\]', ty.replace(' ', '')))]
    taken = [(i, x, m[1]) for i, (x, ty) in enumerate(params) if (m := re.fullmatch(r'own\[(\w+)\]', ty.replace(' ', '')))]
    outcome = result and re.fullmatch(r'Result\s*<\s*own\s+(\w+)\s*,\s*usize\s*>', result[1])
    empty = result and re.fullmatch(r'Result\s*<\s*\(\s*\)\s*,\s*usize\s*>', result[1])
    value = result and re.fullmatch(r'Result\s*<\s*(\w+)\s*,\s*usize\s*>', result[1])
    scalar = 'u8' if empty else value and value[1]
    borrowed = result and re.fullmatch(r"Result\s*<\s*(&\s*(?:'\w+\s*)?(?:mut\s*)?\[\s*\w+\s*\])\s*,\s*usize\s*>", result[1])
    if borrowed:
        result = result[0], borrowed[1]
    if not view and result and result[1].startswith('&') and '[' in result[1]:
        if taken or owners or arenas or marks:
            raise No('a returned slice needs an ordinary input')
        result, ensures = loan_header(params, result, requires, ensures, extra, measure, formals, bool(borrowed))
        if borrowed:
            scalar = 'usize'
    if scalar and scalar not in {'u8', 'u16', 'u32', 'u64', 'usize'} | formals:
        raise No('unsupported scalar Result type')
    if result and re.match(r'Result\s*<', result[1]) and not (outcome or scalar):
        raise No('unsupported Result payload or error type')
    if outcome or scalar:
        name = result[0]
        if not name or any(x == name for x, _ in params):
            raise No('a Result needs a distinct name')
        if outcome and (len(taken) != 1 or taken[0][1] != outcome[1]):
            raise No('an ownership result must return the owner taken by value')
        if scalar and (owners or taken):
            raise No('a scalar Result cannot carry an owner')
        slot = ('var', 'pel__outcome_status' if outcome else 'pel__outcome_payload')
        zero, one = ('num', 0), ('num', 1)
        tag, code = ('idx', slot, zero), ('idx', slot, one)
        ok = ('bin', '==', tag, zero)

        def reads_result(e):
            return e == ('var', name) or isinstance(e, (list, tuple)) and any(map(reads_result, e))

        if reads_result([requires, extra, measure]):
            raise No('a Result can only be observed in ensures')

        def metadata(e):
            if isinstance(e, list):
                return [metadata(v) for v in e]
            if not isinstance(e, tuple):
                return e
            if scalar and e == ('var', name):
                raise No('a scalar Result must be observed through its fields')
            if e[0] == 'call' and e[1] in ('#m.is_ok', '#m.error', '#m.value'):
                if e[2] != [('var', name)]:
                    raise No('result observations must refer to the returned value')
                if e[1] == '#m.value':
                    if not scalar:
                        raise No('expected a scalar Result')
                    return ('var', name)
                return ok if e[1] == '#m.is_ok' else code
            return tuple(map(metadata, e))

        result = name, 'own ' + outcome[1] if outcome else scalar
        params.append((slot[1], '& mut [ u64 ]'))
        if borrowed:
            params[-1], params[-2] = params[-2], params[-1]
        requires.append(('bin', '==', ('len', slot), ('num', 2)))
        ensures = metadata(ensures)
        if empty:
            ensures.append(('bin', '==>', ok, ('bin', '==', ('var', name), zero)))
        ensures.extend([('bin', '<=', tag, one), ('bin', '==>', ok, ('bin', '==', code, zero))])
        if scalar:
            ensures.append(('bin', '==>', ('not', ok), ('bin', '==', ('var', name), zero)))
    giving = result[1].split() if result and result[0] else []
    giving = (result[0], giving[1]) if len(giving) == 2 and giving[0] == 'own' else None
    if len(owners) + len(taken) + (1 if giving and not any(x == giving[1] for _, x, _ in taken) else 0) > 1:
        raise No('one owner per signature')
    if giving and giving[1] in arenas:
        b, space = giving
        if b in arenas or any(x == b for x, _ in params) or mentions(requires, b):
            raise No('the returned allocation needs a fresh name')
        result, ensures = allocation_result(b, *arenas[space], ensures)
    elif giving and not taken:
        b, space = giving
        if not any(x == space and re.fullmatch(r'&mut\[(\w+)\]', ty.replace(' ', '')) for x, ty in params):
            raise No('an owner made from %s needs a parameter %s: &mut [u8] or &mut [u64]' % (space, space))
        if any(mentions(e, b) for e in requires):
            raise No('the owner %s cannot appear in requires' % b)
        new = 'pel__made_' + space
        spare.append((space, ('var', new)))
        result = (new, 'usize')
        ensures = [made(e, b, space) for e in ensures] + [('bin', '<=', ('var', new), ('len', ('var', space)))]
    elif owners or taken:
        i, b, elem = (owners or taken)[0]
        if taken and not giving:
            raise No('an owner taken by value must be given back')
        if owners and giving:
            raise No('a borrowed owner is not given back')
        if result is not None and not giving:
            raise No('a function with an owner returns only its length')
        store, length = 'pel__own_' + b, 'pel__len_' + b
        new = ('pel__give_' if taken else 'pel__new_') + b
        spare.append((store, ('var', new)))
        if taken:
            c = giving[0]
            if any(mentions(e, c) for e in requires):
                raise No('the returned owner %s cannot appear in requires' % c)
            ensures = [inputs(e, b, c) for e in ensures]
        params[i:i + 1] = [(store, '& mut [ %s ]' % elem), (length, 'usize')]
        result = (new, 'usize')
        requires = [owned(e, b, False) for e in requires] + [('bin', '<=', ('var', length), ('len', ('var', store)))]
        ensures = [owned(e, b, True, new) for e in ensures] + [('bin', '<=', ('var', new), ('len', ('var', store)))]
    if any(x[0] in ('sys', 'view') for x in extra):
        for stream in ('write', 'read'):
            if stream in named:
                continue
            for text in ('%s.count() == 0' % stream, '%s.len() == 0' % stream):
                quiet = Source(lex(text), {}, {}).expr()
                if quiet not in ensures:
                    ensures.append(quiet)
    info = {'params': params, 'result': result, 'requires': requires, 'ensures': ensures, 'extra': extra, 'measure': measure}
    if marks:
        info['free'] = marks
    if spare:
        info['owner_spare'] = spare
    if borrowed and view:
        info['fallible_view'] = True
    if arenas:
        info['arenas'] = {x: data for x, (_, data) in arenas.items()}
    return info


def mentions(e, b):
    if isinstance(e, list):
        return any(mentions(x, b) for x in e)
    if not isinstance(e, tuple):
        return False
    if len(e) == 2 and e[0] in ('var', 'old') and e[1] == b:
        return True
    return any(mentions(x, b) for x in e)


def inputs(e, b, c):
    is_ = lambda x, n: isinstance(x, tuple) and len(x) == 2 and x[0] == 'var' and x[1] == n
    if isinstance(e, list):
        return [inputs(x, b, c) for x in e]
    if not isinstance(e, tuple):
        return e
    if e == ('call', '#m.seq', [('var', b)]):
        return ('call', '#m.seq', [('old', b)])
    if e == ('call', '#m.keeps_spare', [('var', b)]):
        raise No('expected the returned owner')
    if e[0] == 'len' and is_(e[1], b):
        return ('var', 'pel__len_' + b)
    if e[0] == 'idx' and is_(e[1], b):
        return ('idx', ('old', b), inputs(e[2], b, c))
    if e[0] == 'call' and e[1] == '#m.capacity' and len(e[2]) == 1 and (is_(e[2][0], b) or is_(e[2][0], c)):
        return ('call', e[1], [('old', b)])
    if len(e) == 2 and e[0] == 'old' and e[1] == c:
        raise No('old(%s) of the returned owner' % c)
    if is_(e, c):
        return ('var', b)
    return tuple(inputs(x, b, c) for x in e)


def allocation_result(b, header, data, ensures):
    name = 'pel__allocated_' + header
    r = ('var', name)
    zero, one = ('num', 0), ('num', 1)
    start = ('idx', ('old', header), one)
    end = ('idx', ('var', header), one)
    cap = ('idx', ('var', header), ('num', 2))
    extent = ('bin', '-', end, start)
    size = ('bin', '-', r, one)
    success = ('bin', '<', zero, r)

    def translate(e):
        if isinstance(e, list):
            return [translate(x) for x in e]
        if not isinstance(e, tuple) or not e:
            return e
        if e == ('call', '#m.seq', [('var', b)]):
            return ('call', '#sq_sub', [('var', data), start, ('bin', '+', start, size)])
        if e == ('call', '#m.is_some', [('var', b)]):
            return success
        if e == ('call', '#m.capacity', [('var', b)]):
            return extent
        if e == ('len', ('var', b)):
            return size
        if e[0] == 'idx' and e[1] == ('var', b):
            return ('idx', ('var', data), ('bin', '+', start, translate(e[2])))
        if e in (('var', b), ('old', b)):
            raise No('an allocation result must be inspected')
        return tuple(translate(x) for x in e)

    i = ('var', 'pel__outside')
    outside = ('bin', '||', ('bin', '<', i, start), ('bin', '<=', end, i))
    equal = ('bin', '==', ('idx', ('var', data), i), ('idx', ('old', data), i))
    return (name, 'usize'), translate(ensures) + [
        ('bin', '<=', start, end),
        ('bin', '==>', ('bin', '==', r, zero), ('bin', '==', start, end)),
        ('bin', '==>', success, ('bin', '<=', size, extent)),
        ('quant', True, i[1], zero, cap, ('bin', '==>', outside, equal)),
    ]


def made(e, b, space):
    is_ = lambda x: isinstance(x, tuple) and len(x) == 2 and x[0] == 'var' and x[1] == b
    if isinstance(e, list):
        return [made(x, b, space) for x in e]
    if not isinstance(e, tuple):
        return e
    if e == ('call', '#m.seq', [('var', b)]):
        return ('call', '#sq_sub', [('var', space), ('num', 0), ('var', 'pel__made_' + space)])
    if e == ('call', '#m.keeps_spare', [('var', b)]):
        return kept_spare(space, ('var', 'pel__made_' + space))
    if e[0] == 'len' and is_(e[1]):
        return ('var', 'pel__made_' + space)
    if e[0] == 'idx' and is_(e[1]):
        return ('idx', ('var', space), made(e[2], b, space))
    if e[0] == 'call' and e[1] == '#m.capacity' and len(e[2]) == 1 and is_(e[2][0]):
        return ('len', ('var', space))
    if len(e) == 2 and e[0] in ('var', 'old') and e[1] == b:
        raise No('the owner %s is not a value in a contract' % b)
    return tuple(made(x, b, space) for x in e)


def owned(e, b, after, new=None):
    store = 'pel__own_' + b
    named = lambda x: isinstance(x, tuple) and len(x) == 2 and x[0] in ('var', 'old') and x[1] == b
    if isinstance(e, list):
        return [owned(x, b, after, new) for x in e]
    if not isinstance(e, tuple):
        return e
    if e[0] == 'call' and e[1] == '#m.keeps_spare':
        if e != ('call', '#m.keeps_spare', [('var', b)]) or not after:
            raise No('expected an output buffer')
        return kept_spare(store, ('var', new or 'pel__new_' + b))
    if e[0] == 'call' and e[1] == '#m.seq' and len(e[2]) == 1 and named(e[2][0]):
        current = after and e[2][0][0] == 'var'
        length = (new or 'pel__new_' + b) if current else 'pel__len_' + b
        return ('call', '#sq_sub', [('var' if current else 'old', store), ('num', 0), ('var', length)])
    if e[0] == 'len' and named(e[1]):
        return ('var', (new or 'pel__new_' + b) if after and e[1][0] == 'var' else 'pel__len_' + b)
    if e[0] == 'call' and e[1] == '#m.capacity' and len(e[2]) == 1 and named(e[2][0]):
        return ('len', ('var', store))
    if e[0] == 'idx' and named(e[1]):
        old = e[1][0] == 'old' or not after
        return ('idx', ('old' if old else 'var', store), owned(e[2], b, after, new))
    if named(e):
        raise No('the owner %s is not a value in a contract' % b)
    return tuple(owned(x, b, after, new) for x in e)


def hlex(text):
    out = []
    for m in re.finditer(r"\s+|(\d+)|([A-Za-z_][A-Za-z_0-9']*)|(/\\|\\/|==>|<=>|<=|->|[()!?@~=<+*\\.:,#\[\]-])", text):
        if m.group(1):
            out.append(('num', int(m.group(1))))
        elif m.group(2):
            out.append(('id', m.group(2)))
        elif m.group(3):
            out.append(('sym', m.group(3)))
    return out


class Hol:
    def __init__(self, toks):
        self.t = toks
        self.p = 0

    def peek(self):
        return self.t[self.p] if self.p < len(self.t) else ('end', '')

    def eat(self, v):
        if self.peek()[1] == v and self.peek()[0] != 'num':
            self.p += 1
            return True
        return False

    def need(self, v):
        if not self.eat(v):
            raise No('logic: expected %s at %s' % (v, self.peek()[1]))

    def term(self):
        left = self.imp()
        while self.eat('<=>'):
            left = ('op', '<=>', left, self.imp())
        return left

    def imp(self):
        left = self.disj()
        if self.eat('==>'):
            return ('op', '==>', left, self.imp())
        return left

    def disj(self):
        left = self.conj()
        if self.eat('\\/'):
            return ('op', '\\/', left, self.disj())
        return left

    def conj(self):
        left = self.neg()
        if self.eat('/\\'):
            return ('op', '/\\', left, self.conj())
        return left

    def neg(self):
        if self.eat('~'):
            return ('not', self.neg())
        return self.cmp()

    def cmp(self):
        left = self.add()
        for op in ('=', '<=', '<'):
            if self.eat(op):
                return ('op', op, left, self.add())
        return left

    def add(self):
        left = self.mul()
        while self.eat('+'):
            left = ('op', '+', left, self.mul())
        return left

    def mul(self):
        left = self.app()
        while self.eat('*'):
            left = ('op', '*', left, self.app())
        return left

    def starts(self):
        k, v = self.peek()
        if k == 'num':
            return True
        if k == 'id':
            return v not in ('then', 'else')
        return v in ('(', '!', '?', '@', '\\')

    def app(self):
        head = self.atom()
        args = []
        while self.starts():
            args.append(self.atom())
        return ('app', head, args) if args else head

    def atom(self):
        k, v = self.peek()
        if k == 'num':
            self.p += 1
            return ('num', v)
        if k == 'id' and v == 'if':
            self.p += 1
            c = self.term()
            self.need('then')
            a = self.term()
            self.need('else')
            return ('if', c, a, self.term())
        if k == 'id':
            self.p += 1
            return ('id', v)
        if v == '(':
            self.p += 1
            e = self.term()
            if self.eat(':'):
                self.type()
            self.need(')')
            return e
        if v in ('!', '?', '@', '\\'):
            self.p += 1
            names = []
            while not self.eat('.'):
                if self.eat('('):
                    x = self.peek()[1]
                    self.p += 1
                    self.need(':')
                    names.append((x, self.type()))
                    self.need(')')
                else:
                    names.append((self.peek()[1], ''))
                    self.p += 1
            return ('bind', v, names, self.term())
        raise No('logic: unexpected %s' % (v,))

    def type(self):
        depth, out = 0, []
        while True:
            k, v = self.peek()
            if k == 'end' or (depth == 0 and v == ')'):
                return ' '.join(out)
            depth += v == '('
            depth -= v == ')'
            out.append(str(v))
            self.p += 1


def conjuncts(t):
    if t[0] == 'op' and t[1] == '/\\':
        return [t[2]] + conjuncts(t[3])
    return [t]


def top_clauses(text):
    parts, depth, start = [], 0, 0
    i = 0
    while i < len(text):
        c = text[i]
        if c == '(':
            depth += 1
        elif c == ')':
            depth -= 1
        elif depth == 0 and text.startswith('/\\', i):
            parts.append(text[start:i])
            start = i + 2
            i += 1
        i += 1
    parts.append(text[start:])
    return [p.strip() for p in parts]


def bare(x):
    return x.rstrip("'")


def pattern_context(ctx, variables, fresh, kinds):
    if len(set(variables)) != len(variables):
        raise No('logic: repeated name in a case pattern')
    scope = dict(ctx.get('pattern', {}))
    scope.update(zip(variables, fresh))
    types = dict(ctx['types'])
    types.update(zip(fresh, kinds))
    return dict(ctx, pattern=scope, types=types, depth=ctx['depth'] + 1)


def session_index(descriptor, ctx):
    result = ctx.get('result')
    if result and descriptor == 'v_' + result[0]:
        return Hol(hlex('(DIFF (n_sys (16 * %s + 5)) 1)' % descriptor)).term()
    return ('id', 'n_' + descriptor[2:])


def back(t, ctx):
    go = lambda u: back(u, ctx)
    kind = t[0]
    if kind == 'num':
        return t
    if kind == 'id':
        if t[1] in ctx.get('pattern', {}):
            return ('var', ctx['pattern'][t[1]])
        v = bare(t[1])
        if v == 'T':
            return ('bool', True)
        if v == 'F':
            return ('bool', False)
        if v == 'SNil':
            return ('call', '#nil', [])
        if v == 'n_read' and ctx.get('observed'):
            return ('call', '#m.count', [('var', 'read')])
        if v == 'n_write' and ctx.get('observed'):
            return ('call', '#m.count', [('var', 'write')])
        if v.startswith('v_'):
            x = v[2:]
            return ('old', x) if ctx['after'] and x in ctx['mut'] else ('var', x)
        if v.startswith('w_'):
            return ('var', v[2:])
        if v.startswith('s_'):
            x = v[2:]
            return ('old', x) if ctx['after'] and x in ctx['mut'] else ('var', x)
        if v.startswith('t_'):
            return ('var', v[2:])
        if v.startswith('spec_'):
            return ('call', v[5:], [])
        return ('call', '#' + SAME.get(v, v), [])
    if kind == 'not':
        inner = go(t[1])
        if inner[0] == 'bin' and inner[1] == '==' and inner[2][0] in ('var', 'old') and inner[3] == ('num', 0) and type_of(inner[2][1], ctx) == 'bool':
            return ('not', ('not', inner[2]))
        return ('not', inner)
    if kind == 'if':
        return ('if', go(t[1]), go(t[2]), go(t[3]))
    if kind == 'op':
        return ('bin', INFIX[t[1]], go(t[2]), go(t[3]))
    if kind == 'bind':
        q, names, body = t[1], t[2], t[3]
        if ctx.get('pattern'):
            bound = {n for n, _ in names}
            ctx = dict(ctx, pattern={n: value for n, value in ctx['pattern'].items() if n not in bound})
        if q == '\\':
            return ('lam', [bare(n)[2:] if n.startswith('v_') else n for n, _ in names], go(body))
        if len(names) != 1:
            raise No('logic: a binder of %d names' % len(names))
        x, ty = names[0]
        if x == 'pel_q' and q == '!':
            return extensional(body, ctx)
        name = bare(x)[2:] if x.startswith('v_') else x
        if ty:
            return ('tquant', {'!': 'forall', '?': 'exists', '@': 'choose'}[q], name, kind_of(ty), go(body))
        want = '==>' if q == '!' else '/\\'
        if body[0] == 'op' and body[1] == want and body[2][0] == 'op' and body[2][1] == '/\\':
            lo, hi = body[2][2], body[2][3]
            if lo[0] == 'op' and lo[1] == '<=' and lo[3] == ('id', x) and hi[0] == 'op' and hi[1] == '<' and hi[2] == ('id', x):
                return ('quant', q == '!', name, go(lo[2]), go(hi[3]), go(body[3]))
        raise No('logic: a quantifier that is not a range')
    if kind == 'app':
        head, args = t[1], t[2]
        if head[0] == 'id' and head[1] == 'zheld' and ctx.get('observed') and len(args) == 2 and args[0][0] == 'id' and bare(args[0][1]) == 'p_sys':
            return ('call', 'was_open', [go(args[1])])
        if head[0] == 'id' and head[1] == 'kpre' and ctx.get('observed') and len(args) == 3:
            log, found = args[2], []
            for want in args[:2]:
                name = None
                if want in (('num', 0), ('num', 1)) and log[0] == 'id' and bare(log[1]) == 'e_sys':
                    name = 'read' if want == ('num', 0) else 'write'
                for view, out, at in ctx.get('views', []):
                    if want != ('op', '+', ('op', '*', ('num', 16), at), ('num', out)):
                        continue
                    session = at[0] == 'id' and at[1] not in ctx.get('fixed', ())
                    if not session and log[0] == 'id' and bare(log[1]) == 'e_sys':
                        name = view
                    if session:
                        index = session_index(at[1], ctx)
                        if log[0] == 'app' and log[1] == ('id', 'cut') and len(log[2]) == 3 and log[2][0][0] == 'id' and bare(log[2][0][1]) == 'e_sys' and log[2][1:] == [at, index]:
                            name = view
                if name is None:
                    raise No('logic: an order of views of an unknown stream')
                found.append(('var', name))
            return ('call', '#m.before', found)
        if head[0] == 'id' and head[1] in ('anyseq', 'anycount') and ctx.get('observed') and len(args) == 2 and args[0][0] == 'num' and args[1][0] == 'id' and bare(args[1][1]) == 'e_sys':
            matching_views = [view for view, out, at in ctx.get('views', []) if at[0] in ('any', 'all') and out == args[0][1]]
            if len(matching_views) != 1:
                raise No('logic: a view over all files that the contract does not name once')
            return ('var', matching_views[0]) if head[1] == 'anyseq' else ('call', '#m.count', [('var', matching_views[0])])
        if head[0] == 'id' and bare(head[1]) in ('s_sys', 'n_sys', 'x_sys', 'm_sys') and ctx.get('observed'):
            whole = bare(head[1]) in ('s_sys', 'n_sys')
            name = 'stderr' if whole and args == [('num', 36)] else None
            for view, out, at in ctx.get('views', []):
                kind = ('op', '+', ('op', '*', ('num', 16), at), ('num', out))
                session = at[0] == 'id' and at[1] not in ctx.get('fixed', ())
                if whole and not session and args == [kind]:
                    name = view
                if not whole and session:
                    index = session_index(at[1], ctx)
                    if args == [at, index, kind]:
                        name = view
            if name is None:
                raise No('logic: a view of an unknown stream')
            return ('var', name) if bare(head[1]) in ('s_sys', 'x_sys') else ('call', '#m.count', [('var', name)])
        if head[0] == 'id':
            h = head[1]
            if h in WORDS and len(args) == 2:
                return ('bin', WORDS[h], go(args[0]), go(args[1]))
            if h == 'sq_at' and len(args) == 2:
                return ('idx', go(args[0]), go(args[1]))
            if h in ('sq_len', 'gs_len') and len(args) == 1:
                return ('len', go(args[0]))
            if h == 'gs_at' and len(args) == 2:
                return ('idx', go(args[0]), go(args[1]))
            if h == 'sq_put' and len(args) == 3:
                return ('call', '#put', list(map(go, args)))
            if h == 'sq_of' and len(args) == 2:
                put = putting(args[0], args[1], ctx)
                if put:
                    return put
            if h.startswith('spec_') and h.endswith('_case') and h[5:-5] in ctx['enums'] and len(args) == 1 + len(ctx['enums'][h[5:-5]]):
                arms = []
                scrut = go(args[0])
                for (variant, kinds), arm in zip(ctx['enums'][h[5:-5]], args[1:]):
                    names, fresh = [], []
                    if kinds:
                        if arm[0] != 'bind' or arm[1] != '\\' or len(arm[2]) != len(kinds):
                            raise No('logic: an arm of %s without its %d names' % (variant, len(kinds)))
                        for k, (n, _) in enumerate(arm[2]):
                            fresh.append('_%d_%d' % (ctx['depth'] + 1, k))
                            names.append(n)
                        arm = arm[3]
                    arms.append((variant, fresh, back(arm, pattern_context(ctx, names, fresh, kinds))))
                return ('match', scrut, arms)
            if h.startswith('dec_') and h[4:] in ctx['structs'] and args and ctx.get('result') and ctx.get('after'):
                x, ty = ctx['result']
                if ty == h[4:] and x and [go(a) for a in args] == packed(x, ty, ctx):
                    return ('var', x)
            if h.startswith('dec_') and h[4:] in ctx['enums'] and args:
                given = [go(a) for a in args]
                for x, ty in ctx['types'].items():
                    if named(ty) == h[4:] and given == packed(x, h[4:], ctx):
                        return ('var', x)
            if h.startswith('spec_') and len(args) == 1:
                for name, fields in ctx['structs'].items():
                    for f, _ in fields:
                        if h == 'spec_%s_%s' % (name, f):
                            inner = go(args[0])
                            if inner[0] in ('var', 'old') and named(type_of(inner[1], ctx)) == name:
                                return (inner[0], inner[1] + '.' + f)
            if h.startswith('spec_'):
                return ('call', h[5:], [go(a) for a in args])
            if h in BACK and len(args) == BACK[h][1]:
                given = [go(a) for a in args]
                return ('call', '#m.' + BACK[h][0], given[::-1] if h == 'set_in' else given)
            if h.startswith('v_'):
                return ('call', '#app', [('var', bare(h)[2:])] + [go(a) for a in args])
            return ('call', '#' + SAME.get(h, h), [go(a) for a in args])
        if head[0] == 'app' and head[1] == ('id', 'sq_at') and len(head[2]) == 1 and len(args) == 1:
            return ('idx', go(head[2][0]), go(args[0]))
        raise No('logic: an application of something that is not a name')
    raise No('logic: %s' % kind)


def kind_of(ty):
    words = re.findall(r'[A-Za-z_][A-Za-z_0-9]*|\[u8\]', ty)
    out = []
    for w in words:
        if w in ('nat', 'int', 'num'):
            out.append('nat')
        elif w == '[u8]':
            out.append('seq')
        else:
            out.append(w[5:] if w.startswith('spec_') else w)
    return ' '.join(sorted(out))


def putting(length, fun, ctx):
    if fun[0] != 'bind' or fun[1] != '\\' or fun[2] != [('pel_j', '')]:
        return None
    body = fun[3]
    if body[0] != 'if' or body[1][0] != 'op' or body[1][1] != '=' or body[1][2] != ('id', 'pel_j'):
        return None
    rest = body[3]
    if rest[0] != 'app' or rest[1] != ('id', 'sq_at') or len(rest[2]) != 2 or rest[2][1] != ('id', 'pel_j'):
        return None
    if length != ('app', ('id', 'sq_len'), [rest[2][0]]):
        return None
    return ('call', '#put', [back(rest[2][0], ctx), back(body[1][3], ctx), back(body[2], ctx)])


def extensional(body, ctx):
    q = ('id', 'pel_q')
    if body[0] == 'op' and body[1] == '<=>':
        a, b = body[2], body[3]
        if a[0] == 'app' and a[1] == ('id', 'set_in') and b[0] == 'app' and b[1] == ('id', 'set_in') and a[2][0] == q and b[2][0] == q:
            return ('call', '#set_eq', [back(a[2][1], ctx), back(b[2][1], ctx)])
    if body[0] == 'op' and body[1] == '=':
        a, b = body[2], body[3]
        if a[0] == 'app' and a[1] == ('id', 'map_get') and b[0] == 'app' and b[1] == ('id', 'map_get') and a[2][1] == q and b[2][1] == q:
            return ('call', '#map_eq', [back(a[2][0], ctx), back(b[2][0], ctx)])
    raise No('logic: a quantifier over pel_q')


I32_BIAS = 1 << 31


def signed(e, ctx):
    if e[0] in ('var', 'old'):
        return type_of(e[1], ctx) == 'i32'
    if e[0] == 'cast':
        return e[2] in ('i8', 'i16', 'i32')
    if e[0] == 'neg':
        return True
    if e[0] == 'if':
        return signed(e[2], ctx) or signed(e[3], ctx)
    if e[0] == 'bin' and e[1] in ('+', '-'):
        return signed(e[2], ctx) or signed(e[3], ctx)
    return False


def signed_literal(e):
    polarity = 1
    while e[0] == 'neg':
        polarity = -polarity
        e = e[1]
    return polarity * e[1] if e[0] == 'num' else None


def signed_encoding(e, ctx):
    n = signed_literal(e)
    if n is not None:
        if not -I32_BIAS <= n < I32_BIAS:
            raise No('source: i32 literal outside the signed range')
        return ('num', n + I32_BIAS)
    if e[0] == 'if':
        return ('if', norm(e[1], ctx), signed_encoding(e[2], ctx), signed_encoding(e[3], ctx))
    if not signed(e, ctx):
        raise No('source: expected an i32')
    if e[0] in ('var', 'old') and (e[1] in ctx.get('wire', ()) or e[1] == ctx.get('signed_return')):
        modulus = ('num', LIMITS['u32'])
        bits = ('bin', '%', norm(e, ctx), modulus)
        return ('bin', '%', ('bin', '+', bits, ('num', I32_BIAS)), modulus)
    return norm(e, ctx)


def low_source(e, ctx):
    if e[0] in ('var', 'old') and (e[1] in ctx.get('wire', ()) or e[1] == ctx.get('signed_return')):
        return ('bin', '%', norm(e, ctx), ('num', LIMITS['u32']))
    return signed_encoding(e, ctx) if signed(e, ctx) else norm(e, ctx)


def signed_comparison(op, a, b, ctx):
    def bits(e):
        n = signed_literal(e)
        if n is not None and -I32_BIAS <= n < I32_BIAS:
            return ('num', n % LIMITS['u32'])
        if e[0] == 'var':
            if e[1] == ctx['signed_return']:
                return norm(e, ctx)
            if e[1] in ctx['wire']:
                return ('bin', '%', norm(e, ctx), ('num', LIMITS['u32']))

    if op in ('==', '!=') and ctx.get('signed_return') and ('var', ctx['signed_return']) in (a, b):
        left, right = bits(a), bits(b)
        if left and right:
            return left, right

    def plus(x, y):
        return ('bin', '+', x, y) if x and y else x or y

    def terms(e, sign):
        n = signed_literal(e)
        if n is not None:
            return None, None, n * sign
        if e[0] == 'neg':
            return terms(e[1], -sign)
        if e[0] == 'bin' and e[1] in ('+', '-'):
            x, y, k = terms(e[2], sign)
            u, v, m = terms(e[3], sign if e[1] == '+' else -sign)
            return plus(x, u), plus(y, v), k + m
        encoded = signed_encoding(e, ctx)
        return (encoded, None, -I32_BIAS) if sign == 1 else (None, encoded, I32_BIAS)

    def side(x, y, k):
        e = plus(x, y)
        return plus(e, ('num', k)) if k > 0 else e or ('num', 0)

    x, y, k = terms(a, 1)
    u, v, m = terms(b, -1)
    return side(x, u, k + m), side(v, y, -k - m)


def norm(e, ctx):
    go = lambda u: norm(u, ctx)
    kind = e[0]
    if kind in ('num', 'bool'):
        return e
    if kind in ('var', 'old'):
        x = e[1]
        base = x.split('.')[0]
        at = 'old' if kind == 'old' and ctx['after'] and base in ctx['mut'] else 'var'
        if ctx['flat'] and '.' in x and named(ctx['types'].get(base)) in ctx['structs']:
            ty = ctx['types'][base]
            flat = leaves(named(ty), ctx['structs'])
            rest = x.split('.', 1)[1]
            if ty.strip().startswith('&') and '[' not in ty and rest in dict(flat):
                cell = ('idx', (at, base), ('num', [f for f, _ in flat].index(rest)))
                return ('not', ('bin', '==', cell, ('num', 0))) if dict(flat)[rest] == 'bool' else cell
            return (at, x.replace('.', '_'))
        if not ctx['flat'] and type_of(x, ctx) == 'bool' and '.' in x:
            return ('not', ('not', (at, x)))
        return (at, x)
    if kind == 'match':
        scrut = go(e[1])
        order = None
        for name, variants in ctx['enums'].items():
            if all(any(v == a[0] for v, _ in variants) for a in e[2]):
                order = [v for v, _ in variants]
                break
        if order is None or sorted(a[0] for a in e[2]) != sorted(order):
            raise No('source: a match that does not name each variant once')
        arms = sorted(e[2], key=lambda a: order.index(a[0]))
        kinds = dict(ctx['enums'][name])
        ctx['depth'] += 1
        out = []
        for variant, binds, body in arms:
            if len(binds) != len(kinds[variant]):
                raise No('source: an arm of %s with %d names' % (variant, len(binds)))
            names, fresh = {}, []
            for k, b in enumerate(binds):
                fresh.append('_%d_%d' % (ctx['depth'], k))
                ctx['types'][fresh[-1]] = kinds[variant][k]
                if isinstance(b, dict):
                    for to, f in b.items():
                        names[to] = fresh[-1] + '.' + f
                else:
                    names[b] = fresh[-1]
            out.append((variant, fresh, go(rename(body, names))))
        ctx['depth'] -= 1
        return ('match', scrut, out)
    if kind == 'len':
        if ctx['flat'] and e[1][0] in ('var', 'old') and rows(e[1][1], ctx):
            return ('var', e[1][1] + '__n')
        inner = go(e[1])
        if inner[0] == 'old' and '.' not in inner[1]:
            inner = ('var', inner[1])
        return ('len', inner)
    if kind == 'idx':
        if ctx['flat'] and e[1][0] in ('var', 'old') and '.' in e[1][1] and rows(e[1][1].split('.')[0], ctx):
            base, rest = e[1][1].split('.', 1)
            flat = leaves(rows(base, ctx), ctx['structs'])
            if rest not in dict(flat):
                raise No('source: the field %s of a row' % rest)
            at = 'old' if e[1][0] == 'old' and ctx['after'] and base in ctx['mut'] else 'var'
            cell = ('idx', (at, base), scaled(len(flat), go(e[2]), [f for f, _ in flat].index(rest)))
            return ('not', ('bin', '==', cell, ('num', 0))) if dict(flat)[rest] == 'bool' else cell
        return ('idx', go(e[1]), go(e[2]))
    if kind == 'not':
        return ('not', go(e[1]))
    if kind == 'cast':
        if e[2] in ('i8', 'i16'):
            width = int(e[2][1:])
            half = 1 << (width - 1)
            modulus = ('num', half * 2)
            source = low_source(e[1], ctx)
            raw = ('bin', '%', source, modulus)
            low = ('bin', '%', ('bin', '+', raw, ('num', half)), modulus)
            return ('bin', '+', low, ('num', I32_BIAS - half))
        if e[2] in ('u8', 'u16') and signed(e[1], ctx):
            return ('bin', '%', low_source(e[1], ctx), ('num', LIMITS[e[2]]))
        if e[2] == 'i32' or (e[2] == 'u32' and signed(e[1], ctx)):
            if e[2] == 'i32' and signed(e[1], ctx):
                return signed_encoding(e[1], ctx)
            modulus = ('num', LIMITS['u32'])
            bits = ('bin', '%', go(e[1]), modulus) if e[2] == 'i32' else signed_encoding(e[1], ctx)
            return ('bin', '%', ('bin', '+', bits, ('num', I32_BIAS)), modulus)
        if e[2] in ('u8', 'u16', 'u32'):
            return ('bin', '%', go(e[1]), ('num', LIMITS[e[2]]))
        return go(e[1])
    if kind == 'if':
        return ('if', go(e[1]), go(e[2]), go(e[3]))
    if kind == 'bin':
        op = e[1]
        if op in ('==', '!=', '<', '>', '<=', '>=') and (signed(e[2], ctx) or signed(e[3], ctx)):
            x, y = signed_comparison(op, e[2], e[3], ctx)
        else:
            x, y = go(e[2]), go(e[3])
        if op == '>':
            return ('bin', '<', y, x)
        if op == '>=':
            return ('bin', '<=', y, x)
        if op == '!=':
            return ('not', ('bin', '==', x, y))
        if op in ('<<', '>>'):
            if y[0] != 'num' or y[1] >= 64:
                raise No('a shift by something that is not a literal')
            return ('bin', '*' if op == '<<' else '/', x, ('num', 1 << y[1]))
        return ('bin', op, x, y)
    if kind == 'call':
        if e[1] == 'f64_bits' and len(e[2]) == 1 and e[2][0][0] in ('var', 'old') and type_of(e[2][0][1], ctx) == 'f64':
            return go(e[2][0])
        args = []
        signed_args = ctx.get('signed_params', {}).get(e[1], ())
        for i, a in enumerate(e[2]):
            a = signed_encoding(a, ctx) if i in signed_args else go(a)
            if not e[1].startswith('#') and a[0] in ('var', 'old') and named(type_of(a[1], ctx)) in ctx['structs'] and '[' not in (type_of(a[1], ctx) or ''):
                for f, ty in leaves(named(type_of(a[1], ctx)), ctx['structs']):
                    args.append(go((a[0], a[1] + '.' + f)))
            else:
                args.append(a)
        return ('call', NAMES.get(e[1], e[1]), args)
    if kind == 'quant':
        return ('quant', e[1], e[2], go(e[3]), go(e[4]), go(e[5]))
    if kind == 'tquant':
        return ('tquant', e[1], e[2], kind_of(e[3]), go(e[4]))
    if kind == 'lam':
        return ('lam', e[1], go(e[2]))
    raise No('source: %s' % kind)


def rows(x, ctx):
    ty = ctx['types'].get(x) or ''
    return named(ty) if '[' in ty and named(ty) in ctx['structs'] else None


def scaled(k, i, j):
    if i[0] == 'num':
        return ('num', k * i[1] + j)
    base = i if k == 1 else ('bin', '*', ('num', k), i)
    return base if j == 0 else ('bin', '+', base, ('num', j))


def unnot(e):
    if isinstance(e, list):
        return [unnot(x) for x in e]
    if not isinstance(e, tuple):
        return e
    while e and e[0] == 'not' and e[1][0] == 'not' and e[1][1][0] == 'not':
        e = e[1][1]
    return tuple(unnot(x) for x in e)


def implied(part, ctx):
    out = []
    lens, limits = [], []
    for x, ty in ctx['params']:
        name = named(ty)
        if name not in ctx['structs'] or not ty.strip().startswith('&'):
            continue
        flat = leaves(name, ctx['structs'])
        k = len(flat)
        if part == 'ensures' and x not in ctx['mut']:
            continue
        if '[' in ty:
            n = ('var', x + '__n')
            lens.append(('bin', '==', ('len', ('var', x)), n if k == 1 else ('bin', '*', ('num', k), n)))
            for j, (f, t) in enumerate(flat):
                if t in LIMITS:
                    cell = ('idx', ('var', x), scaled(k, ('var', 'pel__j'), j))
                    limits.append(('quant', True, 'pel__j', ('num', 0), n, ('bin', '<', cell, ('num', LIMITS[t]))))
        else:
            lens.append(('bin', '==', ('len', ('var', x)), ('num', k)))
            for j, (f, t) in enumerate(flat):
                if t in LIMITS:
                    limits.append(('bin', '<', ('idx', ('var', x), ('num', j)), ('num', LIMITS[t])))
    return (lens if part == 'requires' else []) + limits


def places(name, ctx):
    if name in ctx['structs']:
        fields = ctx['structs'][name]
        if any(ty not in LIMITS and ty not in ("u64", "usize") for _, ty in fields):
            return []
        return [(LIMITS.get(t, 1 << 64) - 1).bit_length() for _, t in fields]
    variants = ctx['enums'][name]
    bits = [max(1, (len(variants) - 1).bit_length())]
    k = 0
    while True:
        found = None
        for _, kinds in variants:
            flat = []
            for ty in kinds:
                flat += [t for _, t in leaves(named(ty), ctx['structs'])] if named(ty) in ctx['structs'] else [ty]
            if k < len(flat):
                found = flat[k]
                break
        if found is None:
            return bits
        bits.append((LIMITS[found] - 1).bit_length() if found in LIMITS else 64)
        k += 1


def packed(x, name, ctx):
    bits = places(name, ctx)
    if not bits or sum(bits) > 64:
        return None
    out, at = [], 0
    for j, b in enumerate(bits):
        e = ('var', x)
        if at:
            e = ('bin', '/', e, ('num', 1 << at))
        if j + 1 < len(bits):
            e = ('bin', '%', e, ('num', 1 << b))
        out.append(e)
        at += b
    return out


def tag_limits(ctx):
    out = []
    if not ctx['result'] or named(ctx['result'][1]) not in ctx['enums']:
        return out
    x, name = ctx['result'][0], named(ctx['result'][1])
    cells = packed(x, name, ctx)
    n = len(ctx['enums'][name])
    if cells and n < (1 << places(name, ctx)[0]):
        out.append(('bin', '<', cells[0], ('num', n)))
    return out


def lenless(e):
    if e[0] == 'len' and e[1][0] == 'old' and '.' not in e[1][1]:
        return ('len', ('var', e[1][1]))
    if e[0] in ('num', 'bool', 'var', 'old'):
        return e
    return tuple(lenless(x) if isinstance(x, tuple) else [lenless(y) if isinstance(y, tuple) else y for y in x] if isinstance(x, list) else x for x in e)


PREC = {'<==>': 0, '==>': 0, '||': 1, '&&': 2, '==': 3, '<': 3, '<=': 3, '|': 4, '^': 5, '&': 6, '+': 8, '-': 8, '*': 9, '/': 9, '%': 9}


def show(e, level=0):
    kind = e[0]
    if kind == 'num':
        return str(e[1])
    if kind == 'bool':
        return 'true' if e[1] else 'false'
    if kind == 'var':
        return e[1]
    if kind == 'old':
        return 'old(%s)' % e[1]
    if kind == 'len':
        return show(e[1], 11) + '.len()'
    if kind == 'idx':
        return '%s[%s]' % (show(e[1], 11), show(e[2]))
    if kind == 'not':
        return '!' + show(e[1], 10)
    if kind == 'if':
        return 'if %s { %s } else { %s }' % (show(e[1]), show(e[2]), show(e[3]))
    if kind == 'bin':
        p = PREC[e[1]]
        if p == 0:
            text = '%s %s %s' % (show(e[2], 1), e[1], show(e[3], 0))
        elif p == 3:
            text = '%s %s %s' % (show(e[2], 4), e[1], show(e[3], 4))
        else:
            text = '%s %s %s' % (show(e[2], p), e[1], show(e[3], p + 1))
        return '(%s)' % text if p < level or (p == 0 and level > 0) else text
    if kind == 'call':
        f = e[1]
        if f == '#nil':
            return '[]'
        if f == '#put':
            return '%s.put(%s, %s)' % (show(e[2][0], 11), show(e[2][1]), show(e[2][2]))
        if f == '#sq_sub':
            return '%s[%s..%s]' % (show(e[2][0], 11), show(e[2][1], 4), show(e[2][2], 4))
        if f == '#app':
            return '%s(%s)' % (show(e[2][0], 11), ', '.join(show(a) for a in e[2][1:]))
        if f.startswith('#m.') and e[2]:
            return '%s.%s(%s)' % (show(e[2][0], 11), f[3:], ', '.join(show(a) for a in e[2][1:]))
        return '%s(%s)' % (f.lstrip('#'), ', '.join(show(a) for a in e[2]))
    if kind == 'quant':
        text = '%s %s in %s..%s: %s' % ('forall' if e[1] else 'exists', e[2], show(e[3], 4), show(e[4], 4), show(e[5]))
        return '(%s)' % text if level > 0 else text
    if kind == 'tquant':
        text = '%s %s: %s: %s' % (e[1], e[2], e[3], show(e[4]))
        return '(%s)' % text if level > 0 else text
    if kind == 'lam':
        return '|%s| %s' % (', '.join(e[1]), show(e[2]))
    if kind == 'match':
        arms = ', '.join('%s%s => %s' % (v, '(%s)' % ', '.join(n) if n else '', show(b)) for v, n, b in e[2])
        return 'match %s { %s }' % (show(e[1]), arms)
    return '<%s>' % kind


def link_inputs(build):
    listing = Path(build, 'program.uses')
    uses = [Path(x.strip()).name for x in listing.read_text().splitlines()] if listing.is_file() else []
    packs = [Path(build, x).with_suffix('.thy') for x in uses if re.fullmatch(r'program_pack\d+\.lib', x)]
    return uses, [Path(build, 'program.thy'), *packs]


def command_units(build):
    uses, scripts = link_inputs(build)
    bodies = {m[1] for x in uses if (m := re.fullmatch(r'(\w+)_body\.lib', x))}
    machines = {name for path in scripts for name in re.findall(r'\bpel_(\w+)_machine\b', path.read_text())}
    return bodies | machines


def check_addresses(name, f, text):
    wanted = [item[1] for item in f.get('extra', ()) if item[0] == 'nonnull']
    guard = r'\b0\s*<\s*\(?r\s+\d+\b'
    if not wanted and not re.search(guard, text):
        return
    parts = re.findall(r'^define pel_' + re.escape(name) + r'_spec\s+([^;=]*)=([^;]*);', text, re.M)
    if len(parts) != 1:
        raise No('missing or duplicate register specification for ' + name)
    header, spec = (' '.join(part.split()) for part in parts[0])
    if not wanted and not re.search(guard, spec.partition(f'pel_{name}_call ')[0]):
        return
    if not wanted or len(set(wanted)) != len(wanted) or name == 'main':
        raise No('invalid nonnull declaration for ' + name)
    if header != ('(U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) '
                  '(t:elog) (Q:num -> (num -> num) -> elog -> bool)'):
        raise No('unexpected register specification parameters for ' + name)
    pos = 0
    names, args, facts, unique, shared = [], [], [], [], []
    bounds = {'u8': 256, 'u16': 65536, 'u32': 4294967296}
    for param, ty in f['params']:
        if not ty.startswith('& '):
            if ty in bounds:
                facts.append(f'r {pos} < {bounds[ty]}')
            args.append(f'(r {pos})')
            pos += 1
            continue
        seq = 's_' + param
        names.append(seq)
        args.append(seq)
        wide = ty in ('& [ u64 ]', '& mut [ u64 ]')
        if param in wanted:
            if not wide:
                raise No('nonnull expects a word slice in ' + name)
            facts.append(f'0 < r {pos}')
        size = pos + 1
        read = 'readq' if wide else 'reads'
        extent = f'8 * r {size}' if wide else f'r {size}'
        facts.extend([f'sq_len {seq} = r {size}', f'{read} U h (r {pos}) (r {size}) (sq_at {seq})',
                      f'r {size} < {1 << (60 if wide else 63)}'])
        if ty.startswith('& mut '):
            facts.append(rf'(!p. r {pos} <= p /\ p < r {pos} + {extent} ==> V p)' if wide
                         else f'(!i. i < r {size} ==> V (r {pos} + i))')
            unique.append((pos, extent, wide))
        else:
            shared.append((pos, extent, wide))
        pos += 2
    if pos > 8 or any('s_' + param not in names for param in wanted):
        raise No('invalid nonnull parameter in ' + name)
    outputs = []
    for i, (base, extent, wide) in enumerate(unique):
        for other, span, _ in shared + unique[i + 1:]:
            facts.append(f'(!i j. i < {extent} ==> j < {span} ==> ~(r {base} + i = r {other} + j))')
        target = f'(w {i})' if len(unique) > 1 else 'w'
        cell = f'load 8 h1 (r {base} + 8 * i)' if wide else f'h1 (r {base} + i)'
        outputs.extend([f'sq_len {target} = r {base + 1}', f'(!i. i < r {base + 1} ==> {cell} = sq_at {target} i)'])
    post = r'(\v (w:num) t1. !h1. Q v h1 t1)'
    if outputs:
        post = r'(\v w t1. !h1. ' + ' /\\ '.join(outputs) + ' ==> Q v h1 t1)'
    facts.append(f'pel_{name}_call ' + ' '.join(args) + ' t ' + post)
    expected = 'evlog t /\\ ?' + ' '.join(names) + '. ' + ' /\\ '.join(facts)
    if expected != spec:
        raise No('nonnull register specification differs from source for ' + name)


def faces(build, required=None, functions=None):
    out = {}
    checked = set()
    for name in sorted(os.listdir(build)):
        if not name.endswith('_face.thy') and not name.endswith('_shape.thy'):
            continue
        text = Path(build, name).read_text()
        if functions is not None and name.endswith('_face.thy'):
            unit = name[:-len('_face.thy')]
            if unit in functions and (required is None or unit in required):
                check_addresses(unit, functions[unit], text)
                checked.add(unit)
        for m in re.finditer(r'define pel_(\w+?)_(requires|ensures|vrequires|vensures|may)((?: \([^()]*\))*) =\s*(.*?);[ \t]*(?:\n|$)', text, re.S):
            unit, field = m[1], m[2]
            if required is not None:
                if unit not in required:
                    continue
                if field in out.get(unit, {}):
                    raise No('duplicate definition of pel_%s_%s' % (unit, field))
                if name not in (unit + '_face.thy', unit + '_shape.thy'):
                    raise No('misplaced definition of pel_%s_%s' % (unit, field))
            binders = re.findall(r'\((\w+\'*):([^()]*)\)', m.group(3))
            out.setdefault(unit, {})[field] = (binders, m.group(4))
    if required is not None and required - out.keys():
        raise No('missing linked interfaces: ' + ', '.join(sorted(required - out.keys())))
    if functions is not None:
        for unit in sorted(out.keys() - checked):
            if any(item[0] == 'nonnull' for item in functions.get(unit, {}).get('extra', ())):
                raise No('missing register specification for ' + unit)
    return out


VIEWED = {'reads': 3, 'writes': 4, 'opens': 5, 'closes': 6, 'stats': 7, 'truncates': 8}


def frame_text(framed):
    kinds = []
    if any(x[0] == 'sys' for x in framed):
        kinds.append(' /\\ ~(pel_k = 36)')
    for x in framed:
        if x[0] == 'view':
            off = x[2]
            if x[3][0] == 'all':
                continue
            if x[3][0] == 'any':
                part = ' /\\ ~(anyk %d pel_k)' % off
                if part not in kinds:
                    kinds.append(part)
                continue
            kinds.append(' /\\ ~(pel_k = %s)' % (str(16 * x[3][1] + off) if x[3][0] == 'num' else '(16 * %s + %d)' % (x[3][1], off)))
    return '(!pel_k. 3 <= pel_k%s ==> n_sys pel_k = 0)' % ''.join(kinds)


def file_view(s, out):
    if s.eat('any'):
        s.need('file')
        s.need('as')
        return ('view', s.name(), out, ('any',))
    s.need('file')
    k, v = s.peek()
    if k == 'num':
        at = ('num', v)
    elif k == 'id':
        at = ('id', 'v_' + v)
    else:
        raise No('a file is a name or a number')
    s.p += 1
    s.need('as')
    return ('view', s.name(), out, at)


def closes_at_end(text):
    depth = 0
    for i, c in enumerate(text):
        if c == '(':
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                return i == len(text) - 1
    return False


def ghost_names(f):
    bound = {x for x, _ in f['params']} | ({f['result'][0]} if f['result'] else set())
    out = []
    for x in f.get('extra', []):
        if x[0] == 'view' and x[3][0] == 'id' and x[3][1][2:] not in bound and x[3][1][2:] not in out:
            out.append(x[3][1][2:])
    return out


def watch_claims(f):
    extra = f.get('extra', [])
    kinds = {x[1]: 16 * x[3][1] + x[2] for x in extra
             if x[0] == 'view' and x[2] in (3, 4) and x[3][0] == 'num'}
    claims = []
    for x in extra:
        if x[0] != 'throughout':
            continue
        _, predicate, a, b = x
        if ('open',) not in extra or a not in kinds or b not in kinds or kinds[a] == kinds[b]:
            raise No('throughout needs two distinct fixed file streams and may not return')
        claim = [('num', kinds[a]), ('num', kinds[b]), ('id', 'spec_' + predicate)]
        if claim in claims:
            raise No('duplicate throughout clause')
        claims.append(claim)
    return claims


def observations(name, f, face, ctx):
    monitors = watch_claims(f)
    bounds = [x for x in f.get('extra', []) if x[0] == 'reads']
    writes = [x for x in f.get('extra', []) if x[0] == 'writes']
    writes = writes[:1]
    if len([x for x in f.get('extra', []) if x[0] == 'open']) > 1:
        raise No('more than one may not return clause')
    sys = [x for x in f.get('extra', []) if x[0] == 'sys']
    if len(sys) > 1:
        raise No('more than one writes stderr clause')
    views = [x for x in f.get('extra', []) if x[0] == 'view']
    names = [x[1] for x in views]
    taken = {'read', 'write', 'stderr'} | {x for x, _ in f['params']} | ({f['result'][0]} if f['result'] else set())
    if len(set(names)) != len(names) or (taken | set(ghost_names(f))) & set(names):
        raise No('a file view whose name is already taken')
    sys = sys or views
    if views and not writes:
        writes = [('writes',)]
    if len(bounds) > 1 and all(b[1] is None for b in bounds):
        bounds = bounds[:1]
    anyb = len(bounds) == 1 and bounds[0][1] is None
    if anyb:
        writes = writes or [('writes',)]
    if writes and not bounds:
        bounds = [('reads', ('num', 0), ('num', 0))]
    if sys and bounds[0][1] is not None and bounds[0][1:] != (('num', 0), ('num', 0)):
        raise No('a bound on reads together with writes stderr')
    anyb = anyb or bool(sys)
    if not bounds and 'may' not in face:
        return 0
    if len(bounds) != 1 or 'may' not in face:
        raise No('source and logic disagree on the reads clause')
    binders, text = face['may']
    if binders != face['requires'][0] + [('t', 'elog'), ('t1', 'elog')]:
        raise No('unexpected input or event binders')
    h = Hol(hlex(text))
    t = h.term()
    if anyb:
        ends = [('id', 't'), ('id', 't1')]
        expected = [('app', ('id', 'sys_any' if sys else 'io_any'), ends)]
        expected.extend(('app', ('id', 'watches'), claim + ends) for claim in monitors)
        if h.p != len(h.t) or conjuncts(t) != expected:
            raise No('expected no bound on the added events')
    elif (h.p != len(h.t) or t[:2] != ('app', ('id', 'io_ok' if writes else 'rd_ok')) or len(t[2]) != 4
            or t[2][-2:] != [('id', 't'), ('id', 't1')]):
        raise No('expected a bound on the added read events')
    for label, value, term in zip(('times', 'bytes'), () if anyb else bounds[0][1:], t[2]):
        a = lenless(norm(value, ctx))
        b = lenless(back(term, ctx))
        if a != b:
            raise No(f'{label} bound differs in {name}, expected {show(a)}, got {show(b)}')
    expected = observation_binders(f, writes, sys)
    args = face['ensures'][0]
    if [x for x in args if x[0] in ('s_read', 'n_read', 's_write', 'n_write', 's_sys', 'n_sys', 'x_sys', 'm_sys', 'p_sys', 'e_sys')] != expected or args[-len(expected):] != expected:
        raise No('read observations differ from the declared postcondition')
    return 2 + len(monitors)


def observation_binders(f, writes, sys):
    def count(e):
        return isinstance(e, (tuple, list)) and (
            e == ('call', '#m.count', [('var', 'read')]) or any(count(x) for x in e))
    expected = [('s_read', 'seq')]
    if count(f['ensures']) or writes:
        expected.append(('n_read', 'num'))
    if writes:
        expected += [('s_write', 'seq'), ('n_write', 'num')]
    if sys:
        expected += [('s_sys', 'num -> seq'), ('n_sys', 'num -> num'), ('x_sys', 'num -> num -> num -> seq'), ('m_sys', 'num -> num -> num -> num'), ('p_sys', 'elog'), ('e_sys', 'elog')]
    return expected


def command_target(manifest):
    targets = []
    for line in manifest.splitlines():
        key, eq, value = line.partition('#')[0].partition('=')
        if eq and key.strip() == 'target':
            targets.append(value.strip())
    if '"command"' not in targets:
        return False
    if len(targets) != 1:
        raise No('duplicate command target')
    return True


def free_bound(expr):
    if expr[0] in ('num', 'var'):
        return str(expr[1])
    if expr[0] == 'len':
        return free_bound(expr[1]) + '.len()'
    if expr[0] == 'idx' and expr[1][0] == 'var' and expr[1][1].startswith('pel__record_'):
        return '%s[%s]' % (expr[1][1], free_bound(expr[2]))
    if expr[0] == 'bin' and expr[1] in ('+', '-', '*', '/', '%'):
        return '(%s %s %s)' % (free_bound(expr[2]), expr[1], free_bound(expr[3]))
    raise No('cannot compare free bound ' + show(expr))


def command_record(name, parts, result_name, record, digest):
    if not isinstance(record, dict) or record.get('function') != name or record.get('face') != digest:
        raise No('command freedom record differs from interface for ' + name)
    marked = 'free ' + ', '.join(parts) if parts else None
    if record.get('marked') != marked or ('marked' in record) != bool(parts):
        raise No('command freedom record differs from source for ' + name)
    claims = []
    result, owners = record.get('result'), record.get('bytes')
    if result is not None:
        if not isinstance(result, dict) or not isinstance(result.get('free'), bool) or not isinstance(result.get('name'), str):
            raise No('invalid result freedom record for ' + name)
        if result['free']:
            if result['name'] != result_name:
                raise No('command result free name differs from source for ' + name)
            claims.append(result['name'])
    if not isinstance(owners, list):
        raise No('missing byte freedom records for ' + name)
    for row in owners:
        if not isinstance(row, dict) or 'free' not in row:
            raise No('invalid byte freedom record for ' + name)
        mark = row['free']
        if mark is not None:
            if not isinstance(mark, str) or mark.partition('[')[0] != row.get('owner') or row['owner'] == result_name:
                raise No('invalid byte free clause for ' + name)
            claims.append(mark)
    if sorted(claims) != sorted(parts):
        raise No('command result or byte free clauses differ from source for ' + name)


def same_rows(actual, expected):
    return isinstance(actual, list) and all(isinstance(row, str) for row in actual) and sorted(actual) == sorted(expected)


def command_freedom(fns, found, report):
    if not isinstance(report, dict):
        raise No('missing command report')
    expected = {'free': [], 'owner_spare': []}
    clauses = {}
    for name in found:
        clauses[name] = []
        for key, rows in expected.items():
            marks = fns.get(name, {}).get(key, [])
            parts = [x if e is None else '%s[%s..]' % (x, free_bound(e)) for x, e in marks]
            if parts:
                rows.append('%s: free %s' % (name, ', '.join(parts)))
                clauses[name].extend(parts)
    for key, rows in expected.items():
        if not same_rows(report.get(key, [] if key == 'owner_spare' else None), rows):
            raise No('command %s clauses differ from source' % key)
    return clauses


def command_records(build, fns, found):
    report = json.loads(Path(build, 'report.json').read_bytes())
    clauses = command_freedom(fns, found, report)
    opened = []
    for name, parts in clauses.items():
        record = json.loads(Path(build, name + '.freedom.json').read_bytes())
        digest = sha256(Path(build, name + '_face.thy').read_bytes()).hexdigest()
        result = fns.get(name, {}).get('result')
        command_record(name, parts, result[0] if result else None, record, digest)
        if not isinstance(record.get('exact_mode'), list):
            raise No('missing exact mode obligations for ' + name)
        if record['exact_mode']:
            opened.append(name)
    if not same_rows(report.get('open'), opened):
        raise No('command open obligations differ from the freedom records')


def command_contract(f, face, program):
    params, result = f.get('params', []), f.get('result')
    types = [re.sub(r"'\w+\s+", "", ty).replace(' ', '') for _, ty in params]
    if types != ['&mut[u8]', '&[u8]'] or not result or not result[0] or result[1] != 'usize':
        raise No('expected command main(&mut [u8], &[u8]) -> usize')
    inputs = [('s_' + name, 'seq') for name, _ in params]
    outputs = [('t_' + params[0][0], 'seq'), ('v_' + result[0], 'num')]
    extra = f['extra']
    system = any(x[0] in ('sys', 'view') for x in extra)
    writes = system or ('writes',) in extra or ('reads', None, None) in extra
    if not writes and not any(x[0] == 'reads' for x in extra):
        raise No('missing command observations')
    expected = {
        'requires': inputs,
        'may': inputs + [('t', 'elog'), ('t1', 'elog')],
        'ensures': inputs + outputs + observation_binders(f, writes, system),
    }
    if set(face) != set(expected):
        raise No('missing or unexpected command interface')
    for key, binders in expected.items():
        if face[key][0] != binders:
            raise No('command ' + key + ' binders differ from source')
    opened = extra.count(('open',))
    if opened > 1:
        raise No('more than one may not return clause')
    binder = ' bud' if opened else ''
    convention = 'meets2x' if opened else 'meets2'
    guard = r' (\a h t y. espent bud y /\ pel_main_allowed a h t y)' if opened else ''
    head = (rf'!m0 lo hi p{binder}. aligned p /\ loaded program_machine m0 p /\ lo <= p /\ '
            rf'p + program_size <= hi /\ hi < WORD ==> {convention} tlog (sys_conv lo hi m0) ')
    tail = f' pel_main_writes pel_main_allowed pel_main_spec{guard} p'
    parts = re.split(r'^[ \t]*theorem[ \t]+program_contract[ \t]*:', program, flags=re.M)
    if len(parts) != 2:
        raise No('expected one command program_contract theorem')
    header = re.split(r'^[ \t]*proof[ \t]*$', parts[1], maxsplit=1, flags=re.M)
    if len(header) != 2 or not re.fullmatch(re.escape(head) + r'[0-9]{1,20}' + re.escape(tail),
                                           ' '.join(header[0].split())):
        raise No('command program_contract differs from the source calling convention and may not return clause')


def one(name, f, face, structs, enums):
    lines, bad = [], 0
    if 'error' in f:
        return ['  %s: the source contract is not read: %s' % (name, f['error'])], 1, 0, 0
    value = 'vrequires' in face and 'vensures' in face
    mut = set()
    for key, (binders, _) in face.items():
        if key.startswith('v') != value:
            continue
        for b, _ in binders:
            if b.startswith('t_') or b.startswith('w_'):
                mut.add(b[2:])
    same = ruled = 0
    for part in ('requires', 'ensures'):
        key = 'v' + part if value else part
        if key not in face:
            lines.append('  %s: no %s in the interface' % (name, part))
            bad += 1
            continue
        types = dict(f['params'])
        if f['result']:
            types[f['result'][0]] = f['result'][1]
        ctx = {'after': part == 'ensures', 'mut': mut, 'structs': structs, 'enums': enums, 'types': types, 'depth': 0, 'flat': not value, 'params': f['params'], 'result': f['result'], 'signed_params': f.get('signed_params', {})}
        ctx['wire'] = {x for x, ty in f['params'] if name == 'main' and ty == 'i32'}
        if name == 'main' and part == 'ensures' and f['result'] and f['result'][1] == 'i32':
            ctx['signed_return'] = f['result'][0]
        if part == 'requires' and not value:
            try:
                same += observations(name, f, face, ctx)
            except (No, KeyError) as e:
                lines.append(f'  {name}: reads: {e}')
                bad += 1
        ctx['observed'] = part == 'ensures' and 'may' in face
        ctx['views'] = [x[1:] for x in f.get('extra', []) if x[0] == 'view']
        ctx['fixed'] = {'v_' + x for x, _ in f['params']}
        written = f[part]
        body = face[key][1]
        ghosts = ghost_names(f) if part == 'ensures' and not value else []
        if ghosts:
            head = '(?%s. ' % ' '.join('(v_%s:num) (n_%s:num)' % (g, g) for g in ghosts)
            if not (body.strip().startswith(head) and closes_at_end(body.strip())):
                lines.append('  %s: ensures: the logic does not bind the files %s that the function opens' % (name, ', '.join(ghosts)))
                bad += 1
                continue
            body = body.strip()[len(head):-1]
            for g in ghosts:
                ctx['types'][g] = 'usize'
        texts = top_clauses(body)
        if texts == ['T']:
            texts = []
        framed = [x for x in f.get('extra', []) if x[0] in ('sys', 'view')]
        if framed and part == 'ensures':
            try:
                for claim in reversed(watch_claims(f)):
                    if not texts:
                        raise No('a missing throughout clause')
                    h = Hol(hlex(texts.pop()))
                    if h.term() != ('app', ('id', 'prefixes'), [('id', 'e_sys')] + claim) or h.p != len(h.t):
                        raise No('throughout differs from the postcondition')
                    same += 1
            except No as e:
                lines.append(f'  {name}: {e}')
                bad += 1
            want = frame_text(framed)
            try:
                found = bool(texts) and Hol(hlex(texts[-1])).term() == Hol(hlex(want)).term()
            except No:
                found = False
            if found:
                texts = texts[:-1]
                ruled += 1
            else:
                lines.append('  %s: ensures: the frame of the declared streams is not the last clause of the logic: %s' % (name, want))
                bad += 1
        extra = [lenless(x) for x in implied(part, ctx)] if not value else tag_limits(ctx) if part == 'ensures' else []
        if ctx.get('signed_return'):
            extra.append(('bin', '<', ('var', ctx['signed_return']), ('num', LIMITS['u32'])))
        if extra:
            kept = []
            for t in texts:
                try:
                    got = lenless(unnot(back(Hol(hlex(t)).term(), ctx)))
                except No:
                    kept.append(t)
                    continue
                if got in extra:
                    extra.remove(got)
                    ruled += 1
                else:
                    kept.append(t)
            texts = kept
            for x in extra:
                lines.append('  %s: %s: the implicit clause is not in the logic: %s' % (name, part, show(x)))
                bad += 1
        if len(texts) != len(written):
            lines.append('  %s: %s: %d written, %d in the logic' % (name, part, len(written), len(texts)))
            for t in texts:
                try:
                    lines.append('      logic reads: %s' % show(back(Hol(hlex(t)).term(), ctx)))
                except No as e:
                    lines.append('      logic: %s (%s)' % (t, e))
            bad += 1
            continue
        for k, (w, t) in enumerate(zip(written, texts)):
            try:
                a = lenless(unnot(norm(w, ctx)))
            except No as e:
                lines.append('  %s: %s %d: %s' % (name, part, k + 1, e))
                bad += 1
                continue
            try:
                h = Hol(hlex(t))
                tree = h.term()
                if h.p != len(h.t):
                    raise No('logic: text left over at %s' % (h.peek()[1],))
                b = lenless(unnot(back(tree, ctx)))
            except No as e:
                lines.append('  %s: %s %d: %s' % (name, part, k + 1, e))
                lines.append('      written:     %s' % show(a))
                lines.append('      logic:       %s' % t)
                bad += 1
                continue
            if a == b:
                same += 1
            else:
                lines.append('  %s: %s %d differs' % (name, part, k + 1))
                lines.append('      written:     %s' % show(a))
                lines.append('      logic reads: %s' % show(b))
                bad += 1
    return lines, bad, same, ruled


def lin(e):
    if isinstance(e, list):
        return [lin(x) for x in e]
    if not isinstance(e, tuple):
        return e
    if e and e[0] == 'bin' and e[1] in ('+', '-'):
        got = chain(e)
        if got is not None:
            terms, k = got
            out = None
            for t in terms:
                out = t if out is None else ('bin', '+', out, t)
            if out is None:
                return ('num', k)
            return ('bin', '+', out, ('num', k)) if k else out
    return tuple(lin(x) for x in e)


def chain(e):
    if e[0] == 'num':
        return [], e[1]
    if e[0] == 'bin' and e[1] == '+':
        a, b = chain(e[2]), chain(e[3])
        return a[0] + b[0], a[1] + b[1]
    if e[0] == 'bin' and e[1] == '-' and e[3][0] == 'num':
        a = chain(e[2])
        if a[1] >= e[3][1]:
            return a[0], a[1] - e[3][1]
    return [tuple(lin(x) for x in e)], 0


def vocab(build):
    plain, rules = {}, {}
    for name in sorted(os.listdir(build)):
        if not name.endswith('.thy') or not (name.startswith('vocab') or name.endswith('_face.thy')):
            continue
        text = open(os.path.join(build, name)).read()
        for m in re.finditer(r'define spec_(\w+)((?: \([^()]*\))*) =\s*(.*?);\n', text, re.S):
            if m.group(1).endswith('_raw'):
                continue
            binders = re.findall(r"\((\w+'*):([^()]*)\)", m.group(2))
            plain[m.group(1)] = (binders, m.group(3), m.group(3).strip().startswith('spec_%s_raw' % m.group(1)))
        for m in re.finditer(r'theorem spec_(\w+) \[simp\]: (.*?)\nproof', text, re.S):
            rules[m.group(1)] = m.group(2)
    return plain, rules


def spec_one(name, f, plain, rules, structs, enums):
    if 'error' in f:
        return ['  spec fn %s: the source is not read: %s' % (name, f['error'])], 1, 0
    binders, text, raw = plain[name]
    types = dict(f['params'])
    ctx = {'after': False, 'mut': set(), 'structs': structs, 'enums': enums, 'types': types, 'depth': 0, 'flat': True, 'params': f['params'], 'result': None, 'signed_params': f.get('signed_params', {})}
    wide = []
    for x, ty in f['params']:
        if named(ty) in structs and '[' not in ty:
            wide += [(x + '_' + g.replace('.', '_'), t) for g, t in leaves(named(ty), structs)]
        else:
            wide.append((x, ty))
    lines, bad, same = [], 0, 0

    def differ(what, a, b):
        lines.append('  spec fn %s: %s differs' % (name, what))
        lines.append('      written:     %s' % show(a))
        lines.append('      logic reads: %s' % show(b))

    def logic(t):
        h = Hol(hlex(t))
        tree = h.term()
        if h.p != len(h.t):
            raise No('logic: text left over at %s' % (h.peek()[1],))
        return tree
    try:
        if [bare(b)[2:] for b, _ in binders] != [x if not (f['measure'] and raw and f['measure'] == ('var', x)) else bare(b)[2:] for (x, _), (b, _) in zip(wide, binders)] or len(binders) != len(wide):
            raise No('the parameters are %s in the logic' % ' '.join(b for b, _ in binders))
        if not raw:
            a = lenless(unnot(norm(f['body'], ctx)))
            b = lenless(unnot(back(logic(text), ctx)))
            if a == b:
                return [], 0, 1
            differ('the body', a, b)
            return lines, 1, 0
        measure = f['measure']
        if not measure or measure[0] != 'var' or measure[1] not in types:
            raise No('a recursion that does not count down a parameter')
        n = measure[1]
        at = [x for x, _ in f['params']].index(n)
        body = f['body']
        if named(types[n]) in enums:
            if body[0] != 'match' or body[1] != ('var', n):
                raise No('a recursion on %s that is not one match on it' % n)
            whole = norm(body, ctx)
            for (variant, kinds), (_, fresh, arm) in zip(enums[named(types[n])], whole[2]):
                rule = rules.get('%s_%s' % (name, variant))
                if rule is None:
                    raise No('no rule for %s in the logic' % variant)
                tree = logic(rule)
                while tree[0] == 'bind' and tree[1] == '!':
                    tree = tree[3]
                if tree[0] != 'op' or tree[1] not in ('=', '<=>'):
                    raise No('logic: the rule for %s is not an equation' % variant)
                left = tree[2]
                args = left[2] if left[0] == 'app' else []
                pat = args[at] if at < len(args) else None
                given = pat[2] if pat and pat[0] == 'app' else []
                if len(given) != len(kinds):
                    raise No('logic: the rule for %s binds %d names' % (variant, len(given)))
                if any(g[0] != 'id' for g in given):
                    raise No('logic: expected case pattern variables')
                scope = pattern_context(ctx, [g[1] for g in given], fresh, kinds)
                b = lenless(unnot(back(tree[3], scope)))
                a = lenless(unnot(arm))
                if a == b:
                    same += 1
                else:
                    differ('the case %s' % variant, a, b)
                    bad += 1
            return lines, bad, same
        if body[0] != 'if' or body[1] != ('bin', '==', ('var', n), ('num', 0)):
            raise No('a recursion on %s that does not start with if %s == 0' % (n, n))
        for rule, part, value in (('zero', body[2], ('num', 0)), ('next', body[3], ('bin', '+', ('var', 'rec'), ('num', 1)))):
            stated = rules.get('%s_%s' % (name, rule))
            if stated is None:
                raise No('no rule %s in the logic' % rule)
            tree = logic(stated)
            while tree[0] == 'bind' and tree[1] == '!':
                tree = tree[3]
            if tree[0] != 'op' or tree[1] not in ('=', '<=>'):
                raise No('logic: the rule %s is not an equation' % rule)
            a = lin(lenless(unnot(substitute(norm(part, ctx), n, value))))
            b = lin(lenless(unnot(back(tree[3], ctx))))
            if a == b:
                same += 1
            else:
                differ('the case %s' % rule, a, b)
                bad += 1
        return lines, bad, same
    except No as e:
        return ['  spec fn %s: %s' % (name, e)], 1, 0


def substitute(e, n, value):
    if isinstance(e, list):
        return [substitute(x, n, value) for x in e]
    if not isinstance(e, tuple):
        return e
    if e == ('var', n):
        return value
    return tuple(substitute(x, n, value) for x in e)


def variants(text, binders):
    out = []
    swaps = {'<=': '<', '<': '<=', '/\\': '\\/', '\\/': '/\\', '==>': '/\\', '+': '*', '*': '+', 'DIFF': '+', 'DIV': 'MOD', 'MOD': 'DIV'}
    names = [b for b, _ in binders]
    for m in re.finditer(r"\d+|[A-Za-z_][A-Za-z_0-9']*|/\\|\\/|==>|<=>|<=|[<+*=]", text):
        w = m.group(0)
        new = []
        if w.isdigit():
            new.append(str(int(w) + 1))
        elif w in swaps:
            new.append(swaps[w])
        elif w in names and text[max(0, m.start() - 7):m.start()] == 'sq_len ' and w[:2] in ('s_', 't_'):
            new += [n for n in names if n != w and n[2:] != w[2:] and dict(binders)[n] == 'seq'][:2]
        elif w in names:
            kind = dict(binders)[w]
            new += [n for n in names if n != w and dict(binders)[n] == kind][:2]
        elif w == 'T':
            new.append('F')
        for n in new:
            out.append((m.start(), w, n, text[:m.start()] + n + text[m.end():]))
    parts = top_clauses(text)
    if len(parts) > 1:
        out.append((0, 'a clause', 'nothing', ' /\\ '.join(parts[1:])))
        out.append((0, 'a clause', 'nothing', ' /\\ '.join(parts[:-1])))
    out.append((0, 'nothing', 'a clause', text + ' /\\ (0 < 1)'))
    return out


def attack(name, f, face, structs, enums):
    tried, missed = 0, []
    if 'error' in f or one(name, f, face, structs, enums)[1]:
        return 0, []
    value = 'vrequires' in face and 'vensures' in face
    for part in (('requires', 'ensures', 'may') if 'may' in face and not value else ('requires', 'ensures')):
        key = 'v' + part if value else part
        binders, text = face[key]
        for at, old, new, changed in variants(text, binders):
            other = dict(face)
            other[key] = (binders, changed)
            tried += 1
            try:
                caught = one(name, f, other, structs, enums)[1] > 0
            except Exception:
                caught = True
            if not caught:
                missed.append('  %s: %s: %s became %s at %d and the round trip still passes: %s' % (name, part, old, new, at, changed))
    return tried, missed


def body_tokens(toks, start):
    depth = 0
    for i in range(start, len(toks)):
        depth += toks[i] == ('sym', '{')
        depth -= toks[i] == ('sym', '}')
        if depth == 0:
            return toks[start + 1:i]
    raise No('unterminated executable function')


def resize_transfers(body, params, types, arenas):
    extensions = ('try_extend', 'try_extend_from', 'try_extend_within')
    changes = ('try_reserve',) + extensions
    if not any(('id', op) in body for op in ('resize',) + changes):
        return set()
    tokens = [t if k in ('sym', 'id') else None for k, t in body]
    pools = {}
    for x, ty in params:
        part = re.fullmatch(r'&mut\[(u8|u64)\]', ty.replace(' ', ''))
        if part:
            pools[x] = part.group(1)
    borrowed = {}
    for i, (key, _) in enumerate(params):
        if key.startswith('pel__own_') and key in pools:
            owner = key[len('pel__own_'):]
            if not owner or i + 1 >= len(params) or params[i+1] != ('pel__len_' + owner, 'usize'):
                raise No('missing length of owned buffer')
            borrowed[owner] = (key, -1, -2, True)
    pools.update({x: pools[data] for x, data in arenas.items()})
    transfers = set()
    mutable = {-2} if borrowed else set()
    mobile = set()
    blocks = {}
    stack = []
    for pos, name in enumerate(tokens):
        if name == '{':
            stack.append(pos)
        elif name == '}':
            if not stack:
                raise No('unexpected end of allocation block')
            blocks[stack.pop()] = pos
    if stack:
        raise No('unclosed allocation block')

    def front(live, pool):
        prefix = -1
        for owner, lo, hi, _ in live.values():
            if owner == pool:
                prefix = hi if prefix is not None and prefix == lo else None
        return prefix

    def transfer(live, widths, name, operation, arena=None, top=None):
        region = live.get(name)
        if not region:
            raise No('missing allocation owner for storage change')
        pool, lo, hi, buffer = region
        if hi == -2 and operation not in extensions:
            raise No('cannot resize a parameter owner')
        if operation in changes and (not buffer or hi not in mutable):
            raise No(operation + ' needs a mutable buffer')
        if widths.get(pool) not in ('u8', 'u64'):
            raise No('unknown element width for storage change')
        if arena is not None:
            if pool != arena or operation != 'try_reserve':
                raise No('storage change on an allocation from a different arena')
            if top != hi:
                transfers.add(('copy_from', widths[pool]))
                return True
            return False
        if operation in extensions or front(live, pool) != hi or (operation == 'resize' and lo == -1 and hi in mobile):
            template = 'copy_within' if operation == 'try_extend_within' else 'copy_from'
            transfers.add((template, widths[pool]))
            return True
        return False

    def merge(live, tops, falls, left, right):
        paths = [branch for branch in (left, right) if branch is not None]
        if not paths:
            return live, tops, False
        kept = {x: region for x, region in live.items() if all(x in branch for branch, _ in paths)}
        known = {x: loc for x, loc in tops.items() if all(path.get(x) == loc for _, path in paths)}
        return kept, known, falls

    def block(i, widths, live, tops, arenas):
        widths, live, tops = dict(widths), dict(live), dict(tops)
        falls = True
        while i < len(tokens) and tokens[i] != '}':
            if tokens[i] == 'let':
                j = i + 1 + (tokens[i + 1] == 'mut')
                new = tokens[j]
                op = tokens[j+1:j+3]
                if op == [':', '[']:
                    elem = tokens[j + 3]
                    widths[new] = types.get(elem, elem)
                elif op == ['=', '&']:
                    name = tokens[j + 3 + (tokens[j + 3] == 'mut')]
                    widths[new] = widths.get(name)
                elif op == ['=', 'move']:
                    old = tokens[j + 3]
                    widths[new] = widths.get(old)
                    live = {new if x == old else x: region for x, region in live.items()}
            elif i + 3 < len(tokens) and tokens[i+1] == '.' and tokens[i+2] in changes and tokens[i+3] == '(':
                if not i or tokens[i-1] != 'if':
                    raise No(tokens[i+2] + ' needs a conditional')
                if tokens[i+4:i+7] == ['&', 'mut', 'own']:
                    pool = tokens[i]
                    transfer(live, widths, tokens[i+7], tokens[i+2], pool, tops.get(pool))
                else:
                    transfer(live, widths, tokens[i], tokens[i+2])
            elif tokens[i+1:i+4] == ['.', 'free', '(']:
                live.pop(tokens[i + 4], None)
                tops.pop(tokens[i], None)
            elif tokens[i+1:i+4] == ['.', 'reset', '(']:
                tops.pop(tokens[i], None)
            elif tokens[i] == 'return' or tokens[i] in ('break', 'continue'):
                falls = False
            elif tokens[i] == 'with':
                changing = tokens[i+1:i+2] == ['mut']
                i += changing
                if tokens[i+2:i+3] != ['='] or len(tokens) <= i + 6:
                    raise No('incomplete allocation in resize function')
                new, pool, op = tokens[i+1], tokens[i+3], tokens[i+5]
                if tokens[i+4] == '(':
                    matches, start, depth = [], i + 5, 0
                    for at in range(start, len(tokens)):
                        value = tokens[at]
                        if not depth and value in (',', ')'):
                            arg = tokens[start:at]
                            if arg[:2] == ['&', 'mut']:
                                arg = arg[2:]
                            if len(arg) == 1 and arg[0] in arenas:
                                matches.append(arg[0])
                            if value == ')':
                                break
                            start = at + 1
                        elif value in ('(', '['):
                            depth += 1
                        elif value in (')', ']'):
                            depth -= 1
                    if len(matches) != 1:
                        raise No('an allocation needs one arena argument')
                    pool, op = matches[0], 'receive'
                elif tokens[i+4] != '.' or op not in ('alloc', 'resize', 'buffer', 'push', 'truncate', 'arena'):
                    raise No('unknown allocation in resize function')
                prefix = front(live, pool)
                if prefix in mobile and any(lo == -1 and hi == prefix for _, lo, hi, _ in live.values()):
                    prefix = None
                yes, next_tops = dict(live), dict(tops)
                active = arenas
                if op == 'arena':
                    if not changing or widths.get(pool) not in ('u8', 'u64'):
                        raise No('local arena needs mutable backing storage')
                    active = arenas | {new}
                elif pool in arenas and op == 'buffer':
                    if any(r[0] == pool for r in live.values()):
                        raise No('cannot open an arena buffer with a live allocation')
                    yes[new] = (pool, None, i, True)
                    next_tops.pop(pool, None)
                elif pool in arenas and op in ('alloc', 'receive'):
                    yes[new] = (pool, prefix, i, True)
                    next_tops[pool] = i
                elif op in ('push', 'truncate'):
                    if pool not in live or not live[pool][3]:
                        raise No('unknown buffer owner in resize function')
                    _, old_start, end, _ = live[pool]
                    frozen = (live[pool][0], None if end in mobile and old_start == -1 else old_start, i, True)
                    yes = {new if x == pool else x: frozen if x == pool else region for x, region in live.items()}
                elif op == 'resize':
                    old = tokens[i + 7]
                    if old not in live or live[old][0] != pool or widths.get(pool) not in ('u8', 'u64'):
                        raise No('unknown owner or element width for resize')
                    _, lo, end, buffer = yes.pop(old)
                    if transfer(live, widths, old, 'resize'):
                        lo = None
                    yes[new] = (pool, lo, i, buffer)
                else:
                    yes[new] = (pool, prefix, i, op == 'buffer')
                try:
                    start = tokens.index('{', i + 7)
                except ValueError:
                    raise No('missing allocation block')
                if changing and op != 'arena':
                    mutable.add(i)
                    if 'try_reserve' in tokens[start + 1:blocks[start]]:
                        mobile.add(i)
                i, left = block(start + 1, widths | {new: widths.get(pool)}, yes, next_tops, active)
                if tokens[i:i+2] != ['else', '{']:
                    raise No('missing allocation failure block')
                i, right = block(i + 2, widths, live, tops, arenas)
                live, tops, falls = merge(live, tops, falls, left, right)
                continue
            elif tokens[i] == '{':
                i, left = block(i + 1, widths, live, tops, arenas)
                if tokens[i:i+2] == ['else', '{']:
                    i, right = block(i + 2, widths, live, tops, arenas)
                else:
                    right = (live, tops)
                live, tops, falls = merge(live, tops, falls, left, right)
                continue
            i += 1
        return i + 1, (live, tops) if falls else None

    block(0, pools, borrowed, {}, set(arenas))
    return transfers


def inline_view(name, f, body, types):
    def slice_type(ty):
        parts = ty.split()
        if len(parts) < 4 or parts[0] != '&' or parts[-3] != '[' or parts[-1] != ']':
            raise No('invalid slice type in view ' + name)
        elem = types.get(parts[-2], parts[-2])
        if elem not in ('u8', 'u64'):
            raise No('unsupported view element in ' + name)
        region = parts[1] if parts[1].startswith("'") else None
        return region, 'mut' in parts, elem

    source = Source(body, {}, {})
    checked = f.get("fallible_view", False)
    if checked:
        source.need("if")
        source.expr()
        for token in ("{", "return", "Err", "("):
            source.need(token)
        source.expr()
        for token in (")", ";", "}"):
            source.need(token)
    source.need("return")
    if checked:
        source.need("Ok")
        source.need("(")
    source.need('&')
    write = source.eat('mut')
    origin = source.name()
    source.need('[')
    source.expr()
    source.need('..')
    source.expr()
    source.need(']')
    if checked:
        source.need(")")
    source.need(';')
    params = dict(f['params'])
    if source.p != len(body) or origin not in params or not f['result']:
        raise No('missing returned range in ' + name)
    region, mutable, elem = slice_type(params[origin])
    lifetime, writable, result = slice_type(f['result'][1])
    if (lifetime and lifetime != region or not lifetime and sum(t.startswith('&') for t in params.values()) != 1
            or writable != write or write and not mutable or result != elem):
        raise No('incompatible view signature in ' + name)


def instances(bodies, fns, structs):
    reached, requests = set(), [('main', ())]
    generated = set()
    while requests:
        name, args = requests.pop()
        if (name, args) in reached or name not in bodies:
            continue
        reached.add((name, args))
        formal, body = bodies[name]
        if len(args) != len(formal):
            raise No('wrong number of type arguments for ' + name)
        types = dict(zip(formal, args))
        if 'view' in fns[name].get('kinds', ()):
            inline_view(name, fns[name], body, types)
            continue
        key = name
        if args:
            spec = fns[name].get('template')
            if not spec or len(spec[0]) != len(args):
                raise No('cannot read the generic contract of ' + name)
            params, toks, consts = spec
            encoded = []
            for ty in args:
                if ty in ('u8', 'u16', 'u32', 'u64', 'usize'):
                    encoded.append(ty)
                elif ('layout', ty) in consts:
                    encoded.append('l' + ty.encode('ascii').hex())
                else:
                    raise No('invalid type arguments for ' + name)
            key = name + '__pel_' + '_'.join(encoded)
            fns[key] = header(Source(toks, consts, structs, dict(zip(params, args))))
            generated.add(key)
        for template, elem in sorted(resize_transfers(body, fns[key].get('params', ()), types, fns[key].get('arenas', {}))):
            if template not in bodies:
                raise No('missing ' + template + ' template for storage change')
            requests.append((template, (elem,)))
        calls = Source(body, {}, {})
        for i, (kind, fn) in enumerate(body):
            if kind != 'id' or fn not in bodies:
                continue
            calls.p = i + 1
            bound = []
            if calls.eat('::'):
                if not calls.eat('<'):
                    continue
                bound = calls.list('>', calls.name)
            if calls.at('('):
                requests.append((fn, tuple(types.get(x, x) for x in bound)))
    return generated


def instance_layout(build, name, f):
    expected = []
    slot = 0
    for x, ty in f['params']:
        match = re.fullmatch(r"&\s*(?:'\w+\s+)?(mut\s*)?\[\s*(u8|u64)\s*\]", ty)
        if match:
            mode, width = match.groups()
            kind = ('Wmu' if mode else 'Wro') if width == 'u64' else ('Mu' if mode else 'Ro')
            expected.append((kind, str(slot), str(slot + 1), x))
            slot += 2
        else:
            slot += 1
    shape = os.path.join(build, name + '_shape.thy')
    if not os.path.isfile(shape):
        raise No('missing layout for ' + name)
    source = Path(shape).read_text()
    pieces = re.search(r'define pel_' + re.escape(name) + r'_pieces [^;]*? = ([^;]*);', source, re.S)
    expected.sort(key=lambda piece: piece[0] in ('Ro', 'Wro'))
    layout = 'Pend'
    for kind, base, length, x in reversed(expected):
        layout = f'(Pcons ({kind} (r {base}) (r {length}) s_{x}) {layout})'
    actual = ' '.join(pieces[1].split()) if pieces else None
    if actual != layout:
        raise No(f'{name} slice layout differs from its concrete types: {actual} vs {layout}')


def result_entry(program, f):
    params = f.get('params', [])
    origin = params and re.fullmatch(r'pel__loan_(0|[1-4])_(ref|mut)', params[-1][0])
    expected = bool(params and (origin or params[-1][0] == 'pel__outcome_payload'))
    marker = 'theorem duo_machine_code:'
    if not expected and marker not in program:
        return
    if (not expected or program.count(marker) != 1 or params[-1][1].replace(' ', '') != '&mut[u64]'
            or not f.get('result') or f['result'][1] not in ('usize', 'u8', 'u16', 'u32', 'u64')):
        raise No('wrong Result entry or hidden storage')
    inner = program.partition('theorem program_machine_code:')[2].partition('proof')[0]
    stack = re.search(r'\bstack R W r (\d+)\b', inner)
    if not stack or int(stack[1]) % 16:
        raise No('missing Result implementation frame')
    frame = int(stack[1]) + 32
    outside = rf'~(r 31 <= x + {frame} /\ x < r 31)'
    args, reads, reg = [], [], 0
    source = owned = None
    others = []
    for index, (_, ty) in enumerate(params[:-1]):
        ty = re.sub(r"'\w+\s+", "", ty).replace(' ', '')
        if ty == 'usize':
            args.append(f'(r {reg})')
            reg += 1
            continue
        chosen = bool(origin) and index == int(origin[1])
        write = chosen and origin[2] == 'mut'
        if ty not in (('&mut[u8]', '&mut[u64]') if write else ('&[u8]', '&[u64]')):
            raise No('invalid public Result parameter')
        n = reg + 1
        wide = ty.endswith('[u64]')
        if chosen:
            source = reg, 8 if wide else 1
        span = f'8 * r {n}' if wide else f'r {n}'
        limit = 1 << (60 if wide else 63)
        value = rf'(\i. load 8 h (r {reg} + 8 * i))' if wide else f'(view r h {reg})'
        args.append(f'(sq_of (r {n}) {value})')
        access = r'R x /\ W x' if write else 'R x'
        reads.append(rf'/\ r {reg} + {span} < WORD /\ r {n} < {limit} /\ '
                     rf'(!x. r {reg} <= x /\ x < r {reg} + {span} ==> {access} /\ {outside})')
        if write:
            owned = reg, span, wide
        else:
            others.append((reg, span))
        reg += 2
    if reg > 6:
        raise No('too many Result argument registers')
    inputs = ' '.join(args)
    limit = {'u8': '256', 'u16': '65536', 'u32': '4294967296', 'u64': 'WORD'}.get(f['result'][1])
    bound = rf' /\ a < {limit}' if limit else ''
    count = 2
    returned = r'k 1 <= 1 /\ k 1 = sq_at u 0 /\ k 0 = (if sq_at u 0 = 0 then a else sq_at u 1)'
    if origin:
        if source is None or bound:
            raise No('invalid slice source or offset type')
        count = 1
        base, stride = source
        returned = rf'a + sq_at u 0 <= r {base + 1} /\ k 1 = sq_at u 0 /\ k 0 = r {base} + {stride} * a'
    bound_names, final, kept = 'v u a', '', outside
    if owned:
        at, span, wide = owned
        reads += [rf'/\ (!i j. i < {span} ==> j < {other} ==> ~(r {at} + i = r {base} + j))' for base, other in others]
        cell = f'load 8 h1 (r {at} + 8 * i)' if wide else f'h1 (r {at} + i)'
        bound_names = 'v t u a'
        final = rf' sq_len t = r {at + 1} /\ (!i. i < r {at + 1} ==> {cell} = sq_at t i) /\ '
        kept = rf'{outside} /\ ~(r {at} <= x /\ x < r {at} + {span})'
    outputs = bound_names[:-2]
    contract = rf'''!R W h p r z w nf vf.
        loaded duo_machine h p /\ aligned p /\ p + duo_size < WORD /\ untouched W p (p + duo_size) /\
        fine r h /\ stack R W r {frame} /\
        (!v. sq_len v = {count} ==> pel_main_requires {inputs} v) {' '.join(reads)} ==>
        ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\
        (?{bound_names}. sq_len v = {count} /\ sq_len u = {count} /\{final} pel_main_ensures {inputs} {outputs} a{bound} /\
         {returned}) /\
        abi k r /\ (!x. {kept} ==> h1 x = h x)'''
    if program.partition(marker)[2].partition('proof')[0].split() != contract.split():
        raise No('Result input, payload, tag or frame differs from the public signature')


def stack_entry(build, f):
    params = f.get('params', [])
    script = Path(build) / 'program.thy'
    if not script.is_file():
        return False
    program = script.read_text()
    result_entry(program, f)
    expected = 9 <= len(params) <= 262 and all(t == 'usize' for _, t in params) and (
        f.get('result') and f['result'][1] in ('usize', 'u64'))
    if 'theorem stackgate_machine_code:' not in program:
        if expected:
            raise No('missing native stack argument entry')
        return False
    count = len(params) - 6
    layout = (f'define stackgate_args (r:num -> num) h = sq_of {count} '
              r'(\i. if i = 0 then r 6 else if i = 1 then r 7 else load 8 h (r 31 + 8 * DIFF i 2));')
    if not expected or layout not in ' '.join(program.split()) or program.count('define stackgate_args ') != 1:
        raise No('native stack argument layout differs from the public signature')
    entry = ' '.join(program.split('theorem stackgate_machine_code:', 1)[1].split('proof', 1)[0].split())
    tail = f'r 31 + 8 * {count - 2}'
    args = ' '.join(f'(r {i})' for i in range(6)) + ' (stackgate_args r h)'
    if not all(part in entry for part in (
            f'{tail} < WORD /\\ (!x. r 31 <= x /\\ x < {tail} ==> R x)',
            f'pel_main_requires {args} ==>', f'pel_main_ensures {args} (k 0) /\\ abi k r')):
        raise No('native stack permissions or contract differ from the public signature')
    return True


def argument_block(name, f, native=False):
    params = f.get('params', [])
    if (name == 'main' and not native) or 'trust' in f.get('kinds', ()):
        return False
    indices = []
    slots = 0
    for i, (param, t) in enumerate(params):
        if param.startswith('pel__own_'):
            indices.clear()
        t = t.replace(' ', '')
        if t in ('usize', 'u64', 'u8', 'u16', 'u32'):
            indices.append(i)
            slots += 1
        elif re.fullmatch(r'&(?:mut)?\[(?:u8|u64)\]', t):
            slots += 2
        else:
            return False
    count = slots - 6
    if slots <= 8 or count > len(indices) or count > 256:
        return False
    indices = indices[-count:]
    block = 'pel__arguments_words'
    mapping, limits = {}, []
    for j, i in enumerate(indices):
        var, ty = params[i]
        word = ('idx', ('var', block), ('num', j))
        if ty in ('u8', 'u16', 'u32'):
            limits.append(('bin', '<', word, ('num', LIMITS[ty])))
            word = ('cast', word, ty)
        mapping[var] = word

    def read(e, active=mapping):
        if isinstance(e, list):
            return [read(x, active) for x in e]
        if not isinstance(e, tuple) or not e:
            return e
        if e[0] in ('var', 'old') and e[1] in active:
            return active[e[1]]
        if e[0] == 'quant':
            inner = {x: v for x, v in active.items() if x != e[2]}
            return (*e[:3], read(e[3], active), read(e[4], active), read(e[5], inner))
        return tuple(read(x, active) for x in e)

    f['params'] = [p for i, p in enumerate(params) if i not in indices]
    f['params'].insert(indices[0], (block, '& [ u64 ]'))
    for key in ('requires', 'ensures', 'extra', 'measure'):
        f[key] = read(f[key])
    f['requires'].append(('bin', '==', ('len', ('var', block)), ('num', len(indices))))
    f['requires'].extend(limits)
    return True


def argument_blocks(build, fns, found):
    for name in sorted(found.keys() & fns.keys()):
        native = name == 'main' and stack_entry(build, fns[name])
        if argument_block(name, fns[name], native):
            instance_layout(build, name, fns[name])


def check_instances(build, fns, structs, bodies, found):
    ty = r'(?:usize|u8|u16|u32|u64|l(?:[a-f0-9]{2})+)'
    suffix = r'\w+__pel_' + ty + '(?:_' + ty + ')*'
    compiled = {name for name in found if re.fullmatch(suffix, name)}
    if not compiled and not any(params for params, _ in bodies.values()):
        argument_blocks(build, fns, found)
        return
    required = instances(bodies, fns, structs)
    program = os.path.join(build, 'program.thy')
    if os.path.isfile(program):
        uses, scripts = link_inputs(build)
        listing = os.path.join(build, 'program.uses')
        linked = {match for script in scripts
                  for match in re.findall(r'\bpel_(' + suffix + r')_machine\b', Path(script).read_text())}
        machines = set(re.findall(r'\bpel_(\w+)_machine\b', Path(program).read_text()))
        if required and not linked and 'combined_entry' in machines:
            if not (len(scripts) == 1 and os.path.isfile(listing)
                    and machines == {'combined_entry'}
                    and entry_contract(build, found)):
                raise No('missing specialized entry proof')
            source = {x.removesuffix('_body.lib') for x in uses if re.fullmatch(suffix + '_body.lib', x)}
            if source != required:
                raise No('concrete proofs differ from calls: ' + ', '.join(sorted(source ^ required)))
            if not specialized_signature(fns):
                raise No('expected a byte transfer entry')
        elif required != linked:
            raise No('linked type instances differ from calls: ' + ', '.join(sorted(required ^ linked)))
        for name in compiled - required:
            del found[name]
    if not required <= compiled:
        raise No('missing concrete contracts: ' + ', '.join(sorted(required - compiled)))
    argument_blocks(build, fns, found)
    for name in sorted(required):
        instance_layout(build, name, fns[name])


def byte_argument(found, fns, name, face, shape):
    if not fns or not all(n in fns and n in found for n in ('main', name)):
        return False
    caller, body = fns['main'], fns[name]
    params = caller.get('params')
    if not params:
        return False
    x, ty = params[-1]
    guard = ('bin', '<', ('var', x), ('num', 256))
    requires = list(caller.get('requires', ()))
    if guard not in requires:
        return False
    at = requires.index(guard)
    requires.pop(at)
    if (ty not in ('usize', 'u64') or body.get('params') != [*params[:-1], (x, 'u8')]
            or not body.get('requires') or requires != body['requires']
            or any(caller.get(k) != body.get(k) for k in ('result', 'ensures', 'extra', 'measure'))):
        return False
    expected = found[name].copy()
    if 'requires' not in expected:
        return False
    args, claim = expected['requires']
    parts = top_clauses(claim)
    if len(parts) != len(requires):
        return False
    parts.insert(at, f'(v_{x} < 256)')
    guarded = ' /\\ '.join(parts)
    expected['requires'] = args, guarded
    if expected != found['main']:
        return False
    reg = sum(2 if t.startswith('&') else 1 for _, t in params[:-1])
    guard_text = f' r {reg} < 256 /\\'
    span = r'(?:8 \* )?r [0-7]'
    split = rf' \(!i j\. i < {span} ==> j < {span} ==> ~\(r [0-7] \+ i = r [0-7] \+ j\)\) /\\'
    marker = re.compile(re.escape(guard_text) + rf'(?=(?:{split})*\n    pel_main_call )')
    if face[1].count('\n  ' + guarded + ';') != 1:
        return False
    face = face[0], face[1].replace('\n  ' + guarded + ';', '\n  ' + claim + ';')
    for physical, logical in (face, shape):
        actual, substitutions = marker.subn('', physical)
        if substitutions != 1 or actual != logical:
            return False
    return True


def entry_contract(build, found, name='combined_entry', fns=None):
    if 'main' not in found or name not in found:
        return False

    def load(filename):
        with open(os.path.join(build, filename)) as source:
            return source.read()

    try:
        program = load('program.thy')
        if ('theorem program_leaf_contract:' not in program
                or not all('"pel_' + name + '_' + field + ' = pel_main_' + field + '"' in program
                           for field in ('writes', 'spec'))):
            return False
        face, shape = [(load(name + suffix).replace('pel_' + name + '_', 'pel_main_'), load('main' + suffix))
                       for suffix in ('_face.thy', '_shape.thy')]
        if found[name] == found['main']:
            return face[0] == face[1] and shape[0] == shape[1]
        return byte_argument(found, fns, name, face, shape)
    except OSError:
        return False


def forwarded_depth(build, program, name, expr):
    code = '(within p (p + program_size) (fetch h))'
    prefix = '  meets2 (arm ' + code + ') arm_std '
    suffix = ' pel_main_writes quiet (lift_z pel_main_spec) p'
    def depth(lemma):
        rows = re.findall(r'^theorem program_' + lemma + r': [^\n]*\n' + re.escape(prefix)
                          + r'([0-9]{1,20})' + re.escape(suffix) + r'\nproof$', program, re.M)
        return int(rows[0]) if len(rows) == 1 else -1
    need = depth('leaf_contract')
    bound = depth('contract')
    if need != sum(map(int, expr.split(' + '))) or need % 16 or bound % 16:
        return False
    if f'apply deeper2 "{code}" "p" "{need}"' not in program:
        return False
    if str(need) == expr:
        if 'unfold_at implementation [ww, ff]' not in program:
            return False
    elif (f'have implementation_depth "{expr} = {need}"' not in program
          or 'unfold_at implementation [implementation_depth, ww, ff]' not in program):
        return False
    if need == 0:
        return bound >= 96
    try:
        wrapper = Path(build, 'main_body.thy').read_text()
    except OSError:
        return False
    dep = f'  meets2 (arm f) arm_std n pel_{name}_writes quiet (lift_z pel_{name}_spec) (q + pel_main_size) ==>'
    size = re.findall(r'^theorem pel_main_accepted: [^\n]*\n' + re.escape(dep)
                      + r'\n  meets2 \(arm f\) arm_std \(n \+ (96(?: \+ [0-9]{1,20})?)\)'
                      + r' pel_main_writes quiet \(lift_z pel_main_spec\) q\nproof$', wrapper, re.M)
    return len(size) == 1 and bound == need + sum(map(int, size[0].split(' + ')))


def specialized_signature(fns):
    return any('[' in ty for _, ty in fns.get('main', {}).get('params', ()))


def specialized_stack(build, program, found, scalar=False):
    listing = Path(build, 'program.uses')
    if not listing.is_file():
        raise No('missing specialized proof list')
    paths = [Path(x) for x in listing.read_text().splitlines()]
    bodies = {x.name[:-9] for x in paths if re.fullmatch(r'\w+_body\.lib', x.name)}
    if not {'main', 'combined_entry'} <= bodies or not bodies <= found.keys():
        raise No('missing specialized source body')
    if any(re.fullmatch(r'program_pack\d+\.lib', x.name) for x in paths):
        raise No('unexpected pack in specialized proof')
    roots = {x.parent for x in paths if x.name == 'main_body.lib'}
    if len(roots) != 1:
        raise No('ambiguous specialized proof root')
    root = roots.pop()
    entry = Path(build, 'combined_entry_body.thy')
    legacy = (scalar and entry.is_file()
              and entry.read_text().startswith('theorem pel_combined_entry_pro: ')
              and not any(x.name.endswith('_shape.lib') for x in paths))
    parts = ('body', 'code', 'face') if legacy else ('body', 'code', 'shape', 'face')
    for name in bodies:
        for part in parts:
            key = f'{name}_{part}'
            if ([x for x in paths if x.name == key + '.lib'] != [root / (key + '.lib')]
                    or not all(Path(build, key + ext).is_file() for ext in ('.thy', '.holproof'))):
                raise No('missing entry dependency ' + key)

    def pick(names, op, field):
        values = ['pel_' + name + '_' + field for name in names]
        return ''.join('(' + op + ' ' + v + ' ' for v in values[:-1]) + values[-1] + ')' * (len(values) - 1)

    costs = {}
    stack = [('main', False)]
    visiting = set()
    while stack:
        unit, done = stack.pop()
        if unit in costs:
            continue
        if done:
            frame, children = done
            costs[unit] = frame + max((costs[c] for c in children), default=0)
            visiting.remove(unit)
            continue
        if unit not in bodies or unit == 'combined_entry' or unit in visiting:
            raise No('invalid specialized call graph')
        visiting.add(unit)
        script = Path(build, unit + '_body.thy').read_text()
        stem = 'pel_' + unit
        rows = re.findall(r'^theorem ' + stem + r'_accepted: !f q n\. [^\n]*\n'
                          r'(?:  meets2 \(arm f\) arm_std n ([^\n]+) \(q \+ ' + stem + r'_size\) ==>\n)?'
                          r'  meets2 \(arm f\) arm_std (n|\(n \+ 96(?: \+ [0-9]{1,20})?\)) '
                          + stem + r'_writes quiet \(lift_z ' + stem + r'_spec\) q\nproof$', script, re.M)
        if len(rows) != 1:
            raise No('expected a unique specialized source theorem for ' + unit)
        deps, amount = rows[0]
        children = re.findall(r'\bpel_(\w+)_writes\b', deps)
        if deps and (not children or amount == 'n' or not any(
                deps == pick(children, 'pickm' + suffix, 'writes') +
                ' quiet (lift_z ' + pick(children, 'pick' + suffix, 'spec') + ')' for suffix in ('', '8'))):
            raise No('invalid specialized source premise')
        frame = sum(int(n) for n in re.findall('[0-9]+', amount))
        if frame % 16:
            raise No('unaligned specialized source frame')
        stack.append((unit, (frame, children)))
        stack.extend((child, False) for child in children)
    if not costs['main'] or not re.search(r'^  meets2 \(arm \(within p \(p \+ program_size\) \(fetch h\)\)\) arm_std '
                                          + str(costs['main']) + r' pel_main_writes quiet \(lift_z pel_main_spec\) p\nproof$',
                                          program, re.M):
        raise No('wrong retained source stack bound')
    return costs.keys()


def check_forwarding(build, found, fns):
    file = os.path.join(build, 'program.thy')
    if not os.path.isfile(file):
        return
    with open(file) as source:
        program = source.read()
    if 'theorem program_leaf_contract:' not in program and 'unfold_at implementation [' not in program:
        return
    linked = set(re.findall(r'\bpel_(\w+)_machine\b', program))
    selected = re.findall(r'^  have implementation "meets2 \(arm \(within p \(p \+ program_size\) \(fetch h\)\)\) '
                          r'arm_std \(([0-9]{1,20}(?: \+ [0-9]{1,20})*)\) pel_(\w+)_writes quiet '
                          r'\(lift_z pel_\2_spec\) p" \{ assumption \}$', program, re.M)
    if len(selected) != 1:
        raise No('expected a unique entry implementation')
    expr, name = selected[0]
    if name == 'combined_entry':
        if not entry_contract(build, found):
            raise No('combined_entry: implementation contract differs from main')
        if expr != '0' or linked != {name} or not forwarded_depth(build, program, name, expr):
            raise No('wrong specialized stack proof')
        reached = specialized_stack(build, program, found, scalar=not specialized_signature(fns))
        if any('__pel_' in key and key not in reached for key in found):
            raise No('specialized source does not reach all concrete instances')
        return
    if ('main' in linked or name not in linked or name not in found
            or not entry_contract(build, found, name, fns)
            or not forwarded_depth(build, program, name, expr)
            or expr == '0' and len(linked) != 1):
        raise No('forwarded entry does not preserve the contract of main')


def project(src, build):
    texts = []
    for n in sorted(os.listdir(src)):
        if n.endswith('.pel') or n.endswith('.peli'):
            texts.append(open(os.path.join(src, n)).read())
    lib = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lib')
    bodies = {}
    fns, structs, enums = read_source(texts, bodies)
    specs = SPECS.pop(id(fns), {})
    more = [open(os.path.join(lib, n)).read() for n in sorted(os.listdir(lib)) if n.endswith('.pel') or n.endswith('.peli')]
    library_bodies = {}
    shared, structs2, enums2 = read_source(more, library_bodies)
    for name, entry in library_bodies.items():
        if entry[0]:
            bodies.setdefault(name, entry)
    for k, v in SPECS.pop(id(shared), {}).items():
        specs.setdefault(k, v)
    for k, v in shared.items():
        fns.setdefault(k, v)
    for k, v in structs2.items():
        structs.setdefault(k, v)
    for k, v in enums2.items():
        enums.setdefault(k, v)
    manifest = Path(src, 'pel.toml')
    try:
        command = manifest.is_file() and command_target(manifest.read_text())
        found = faces(build, command_units(build) if command else None, fns)
        if command:
            command_contract(fns.get('main', {}), found.get('main', {}), Path(build, 'program.thy').read_text())
    except (No, OSError, ValueError) as e:
        return ['  command: ' + str(e)], 1, 0, 0, 0
    if 'combined_entry' in found and 'combined_entry' not in fns and 'main' in fns and entry_contract(build, found):
        fns['combined_entry'] = fns['main']
    try:
        check_instances(build, fns, structs, bodies, found)
        check_forwarding(build, found, fns)
    except No as e:
        return ['  executable generics: ' + str(e)], 1, 0, 0, 0
    if command:
        try:
            command_records(build, fns, found)
        except (No, OSError, ValueError) as e:
            return ['  command: ' + str(e)], 1, 0, 0, 0
    signed_params = {name: {i for i, (_, ty) in enumerate(f.get('params', [])) if ty == 'i32'}
                     for name, f in specs.items()}
    for f in [*fns.values(), *specs.values()]:
        f['signed_params'] = signed_params
    lines, bad, same, count, ruled = [], 0, 0, 0, 0
    plain, rules = vocab(build)
    for name in sorted(plain):
        if ATTACK:
            if name not in specs or spec_one(name, specs[name], plain, rules, structs, enums)[1]:
                continue
            binders, text, raw = plain[name]
            trials = []
            if raw:
                used = ['zero', 'next'] + [v for variants_ in enums.values() for v, _ in variants_]
                for key in sorted(rules):
                    if key in [name + '_' + u for u in used] and '=' in rules[key]:
                        head, _, tail = rules[key].partition(' = ')
                        for at, old, new, changed in variants(tail, binders):
                            if old != 'a clause' and new != 'a clause':
                                trials.append((old, new, plain, dict(rules, **{key: head + ' = ' + changed})))
            else:
                for at, old, new, changed in variants(text, binders):
                    if old != 'a clause' and new != 'a clause':
                        trials.append((old, new, dict(plain, **{name: (binders, changed, raw)}), rules))
            for old, new, p2, r2 in trials:
                same += 1
                try:
                    caught = spec_one(name, specs[name], p2, r2, structs, enums)[1] > 0
                except Exception:
                    caught = True
                if not caught:
                    lines.append('  spec fn %s: %s became %s and the round trip still passes' % (name, old, new))
                    bad += 1
            continue
        if name not in specs:
            lines.append('  spec fn %s: in the logic and not in the source' % name)
            bad += 1
            continue
        more, b, s = spec_one(name, specs[name], plain, rules, structs, enums)
        lines += more
        bad += b
        same += s
        WORDS_SEEN[0] += 1
    for name in sorted(found):
        if name not in fns:
            lines.append('  %s: no such function in the source' % name)
            bad += 1
            continue
        count += 1
        if ATTACK:
            tried, missed = attack(name, fns[name], found[name], structs, enums)
            lines += missed
            bad += len(missed)
            same += tried
            continue
        more, b, s, r = one(name, fns[name], found[name], structs, enums)
        lines += more
        bad += b
        same += s
        ruled += r
    return lines, bad, same, count, ruled


ATTACK = False
WORDS_SEEN = [0]


def main():
    global ATTACK
    args = sys.argv[1:]
    quiet = '--quiet' in args
    ATTACK = '--attack' in args
    args = [a for a in args if a not in ('--quiet', '--attack')]
    total_bad = total_same = total_count = 0
    for k in range(0, len(args), 2):
        src, build = args[k], args[k + 1]
        lines, bad, same, count, ruled = project(src, build)
        total_bad += bad
        total_same += same
        total_count += count
        if bad or not quiet:
            if ATTACK:
                print('%s: %d wrong translations tried, %d not caught' % (src, same, bad))
            else:
                print('%s: %d functions, %d clauses read back the same, %d implicit clauses, %d differences' % (src, count, same, ruled, bad))
        for line in lines:
            print(line)
    if ATTACK:
        print('round trip under attack: %d wrong translations of the contracts of %d projects, %d not caught' % (total_same, len(args) // 2, total_bad))
    else:
        print('round trip: %d functions and %d spec fns of %d projects, %d clauses and cases read back from the logic as written, %d differences' % (total_count, WORDS_SEEN[0], len(args) // 2, total_same, total_bad))
    sys.exit(1 if total_bad else 0)


if __name__ == '__main__':
    main()
