F = []


def form(name, ctor, const, fields, args, enc, small, wf=None, sub=None):
    F.append(dict(name=name, ctor=ctor, const=const, fields=fields, args=args, enc=enc, small=small, wf=wf or [], sub=sub or name))


SX = lambda half, high, x: '(if %s < %d then %s else %s + %d)' % (x, half, x, x, high)
W64 = 1 << 64

form('movw', 'Movw sf opc d hw v', 37 << 23, [('sf', 31, 1), ('opc', 29, 2), ('hw', 21, 2), ('v', 5, 16), ('d', 0, 5)],
     dict(sf='sf', opc='opc', d='d', hw='hw', v='v'), dict(sf='sf', opc='opc', hw='hw', v='v', d='d'), ['sf', 'opc', 'hw'])
form('addi', 'AddI sf op s d n v', 34 << 23, [('sf', 31, 1), ('op', 30, 1), ('s', 29, 1), ('sh', 22, 1), ('imm', 10, 12), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', op='op', s='s', d='d', n='n', v='imm * (1 + 4095 * sh)'),
     dict(sf='sf', op='op', s='s', sh='(if v < 4096 then 0 else 1)', imm='(if v < 4096 then v else DIV v 4096)', n='n', d='d'), ['sf', 'op', 's', 'sh'])
form('logi', 'LogI sf opc d n nb ir is', 36 << 23, [('sf', 31, 1), ('opc', 29, 2), ('nb', 22, 1), ('ir', 16, 6), ('is', 10, 6), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', opc='opc', d='d', n='n', nb='nb', ir='ir', **{'is': 'is'}), dict(sf='sf', opc='opc', nb='nb', ir='ir', n='n', d='d', **{'is': 'is'}), ['sf', 'opc', 'nb'])
form('bfm', 'Bfm sf opc d n ir is', 38 << 23, [('sf', 31, 1), ('opc', 29, 2), ('nn', 22, 1), ('ir', 16, 6), ('is', 10, 6), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', opc='opc', d='d', n='n', ir='ir', **{'is': 'is'}), dict(sf='sf', opc='opc', nn='sf', ir='ir', n='n', d='d', **{'is': 'is'}), ['sf', 'opc', 'nn'])
form('extr', 'Extr sf d n m a', 39 << 23, [('sf', 31, 1), ('nn', 22, 1), ('m', 16, 5), ('a', 10, 6), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', d='d', n='n', m='m', a='a'), dict(sf='sf', nn='sf', m='m', a='a', n='n', d='d'), ['sf', 'nn'])
form('pcrel', 'Pcrel op d off', 16 << 24, [('op', 31, 1), ('lo', 29, 2), ('hi', 5, 19), ('d', 0, 5)],
     dict(op='op', d='d', off='(if op = 0 then %s else %s)' % (SX(1048576, W64 - 2097152, '(4 * hi + lo)'), '(if 4 * hi + lo < 1048576 then (4 * hi + lo) * 4096 else (4 * hi + lo) * 4096 + %d)' % (W64 - (1 << 33)))),
     dict(op='op', lo='MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4', hi='DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4', d='d'), ['op'])
form('logr', 'LogR sf opc ng t d n m a', 10 << 24, [('sf', 31, 1), ('opc', 29, 2), ('t', 22, 2), ('ng', 21, 1), ('m', 16, 5), ('a', 10, 6), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', opc='opc', ng='ng', t='t', d='d', n='n', m='m', a='a'), dict(sf='sf', opc='opc', t='t', ng='ng', m='m', a='a', n='n', d='d'), ['sf', 'opc', 't', 'ng'])
form('addr', 'AddR sf op s t d n m a', 11 << 24, [('sf', 31, 1), ('op', 30, 1), ('s', 29, 1), ('t', 22, 2), ('m', 16, 5), ('a', 10, 6), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', op='op', s='s', t='t', d='d', n='n', m='m', a='a'), dict(sf='sf', op='op', s='s', t='t', m='m', a='a', n='n', d='d'), ['sf', 'op', 's', 't'])
form('addx', 'AddX sf op s d n m opt a', (11 << 24) | (1 << 21), [('sf', 31, 1), ('op', 30, 1), ('s', 29, 1), ('m', 16, 5), ('opt', 13, 3), ('a', 10, 3), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', op='op', s='s', d='d', n='n', m='m', opt='opt', a='a'), dict(sf='sf', op='op', s='s', m='m', opt='opt', a='a', n='n', d='d'), ['sf', 'op', 's'])
form('adc', 'Adc sf op s d n m', 208 << 21, [('sf', 31, 1), ('op', 30, 1), ('s', 29, 1), ('m', 16, 5), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', op='op', s='s', d='d', n='n', m='m'), dict(sf='sf', op='op', s='s', m='m', n='n', d='d'), ['sf', 'op', 's'])
form('ccmp', 'Ccmp sf op im n v cnd f', 466 << 21, [('sf', 31, 1), ('op', 30, 1), ('v', 16, 5), ('cnd', 12, 4), ('im', 11, 1), ('n', 5, 5), ('f', 0, 4)],
     dict(sf='sf', op='op', im='im', n='n', v='v', cnd='cnd', f='f'), dict(sf='sf', op='op', v='v', cnd='cnd', im='im', n='n', f='f'), ['sf', 'op', 'im'])
form('csel', 'Csel sf op o2 d n m cnd', 212 << 21, [('sf', 31, 1), ('op', 30, 1), ('m', 16, 5), ('cnd', 12, 4), ('o2', 10, 1), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', op='op', o2='o2', d='d', n='n', m='m', cnd='cnd'), dict(sf='sf', op='op', m='m', cnd='cnd', o2='o2', n='n', d='d'), ['sf', 'op', 'o2'])
form('dp1', 'Dp1 sf opc d n', 726 << 21, [('sf', 31, 1), ('opc', 10, 6), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', opc='opc', d='d', n='n'), dict(sf='sf', opc='opc', n='n', d='d'), ['sf', 'opc'])
form('dp2', 'Dp2 sf opc d n m', 214 << 21, [('sf', 31, 1), ('m', 16, 5), ('opc', 10, 6), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', opc='opc', d='d', n='n', m='m'), dict(sf='sf', m='m', opc='opc', n='n', d='d'), ['sf', 'opc'])
form('dp3', 'Dp3 sf op o0 d n m a', 27 << 24, [('sf', 31, 1), ('op', 21, 3), ('m', 16, 5), ('o0', 15, 1), ('a', 10, 5), ('n', 5, 5), ('d', 0, 5)],
     dict(sf='sf', op='op', o0='o0', d='d', n='n', m='m', a='a'), dict(sf='sf', op='op', m='m', o0='o0', a='a', n='n', d='d'), ['sf', 'op', 'o0'])
form('bcond', 'Bcond cnd off', 84 << 24, [('imm', 5, 19), ('cnd', 0, 4)],
     dict(cnd='cnd', off='sext 262144 18446744073707454464 imm'), dict(imm='MOD (DIV off 4) 524288', cnd='cnd'), ['cnd'])
form('bl', 'Bl off', 37 << 26, [('imm', 0, 26)], dict(off='sext 33554432 18446744073441116160 imm'), dict(imm='MOD (DIV off 4) 67108864'), [])
form('breg', 'Breg op n', 0xD61F0000, [('op', 21, 2), ('n', 5, 5)], dict(op='op', n='n'), dict(op='op', n='n'), ['op'])
form('cbr', 'Cbr sf op t off', 26 << 25, [('sf', 31, 1), ('op', 24, 1), ('imm', 5, 19), ('t', 0, 5)],
     dict(sf='sf', op='op', t='t', off='sext 262144 18446744073707454464 imm'), dict(sf='sf', op='op', imm='MOD (DIV off 4) 524288', t='t'), ['sf', 'op'])
form('tbr', 'Tbr op t b off', 27 << 25, [('b5', 31, 1), ('op', 24, 1), ('b40', 19, 5), ('imm', 5, 14), ('t', 0, 5)],
     dict(op='op', t='t', b='32 * b5 + b40', off='sext 8192 18446744073709486080 imm'), dict(b5='DIV b 32', op='op', b40='MOD b 32', imm='MOD (DIV off 4) 16384', t='t'), ['b5', 'op'])
SZ = '(if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)'
form('ldstu', 'Ldst sz kd t n am off', 57 << 24, [('sz', 30, 2), ('kd', 22, 2), ('imm', 10, 12), ('n', 5, 5), ('t', 0, 5)],
     dict(sz='sz', kd='kd', t='t', n='n', am='0', off='imm * ' + SZ), dict(sz='sz', kd='kd', imm='DIV off %s' % SZ, n='n', t='t'), ['sz', 'kd'], sub='ldst')
form('ldst9', 'Ldst sz kd t n am off', 56 << 24, [('sz', 30, 2), ('kd', 22, 2), ('imm', 12, 9), ('sel', 10, 2), ('n', 5, 5), ('t', 0, 5)],
     dict(sz='sz', kd='kd', t='t', n='n', am='(if sel = 0 then 0 else if sel = 1 then 2 else 1)', off=SX(256, W64 - 512, 'imm')),
     dict(sz='sz', kd='kd', imm='MOD off 512', sel='(if am = 0 then 0 else if am = 1 then 3 else 1)', n='n', t='t'), ['sz', 'kd', 'sel'], sub='ldst')
form('ldsr', 'Ldsr sz kd t n m opt sh', (56 << 24) | (1 << 21) | (2 << 10), [('sz', 30, 2), ('kd', 22, 2), ('m', 16, 5), ('opt', 13, 3), ('sh', 12, 1), ('n', 5, 5), ('t', 0, 5)],
     dict(sz='sz', kd='kd', t='t', n='n', m='m', opt='opt', sh='sh'), dict(sz='sz', kd='kd', m='m', opt='opt', sh='sh', n='n', t='t'), ['sz', 'kd', 'opt', 'sh'])
form('ldlit', 'Ldlit sz kd t off', 24 << 24, [('opc', 30, 2), ('imm', 5, 19), ('t', 0, 5)],
     dict(sz='(if opc = 1 then 3 else 2)', kd='(if opc = 2 then 2 else 1)', t='t', off='sext 262144 18446744073707454464 imm'),
     dict(opc='(if kd = 2 then 2 else if sz = 3 then 1 else 0)', imm='MOD (DIV off 4) 524288', t='t'), ['opc'])
form('ldp', 'Ldp opc l t u n am off', 10 << 26, [('opc', 30, 2), ('sel', 23, 3), ('l', 22, 1), ('imm', 15, 7), ('u', 10, 5), ('n', 5, 5), ('t', 0, 5)],
     dict(opc='opc', l='l', t='t', u='u', n='n', am='(if sel = 2 then 0 else if sel = 3 then 1 else 2)',
          off='(if opc = 2 then (if imm < 64 then imm * 8 else imm * 8 + 18446744073709550592) else if imm < 64 then imm * 4 else imm * 4 + 18446744073709551104)'),
     dict(opc='opc', sel='(if am = 0 then 2 else if am = 1 then 3 else 1)', l='l', imm='MOD (DIV off (if opc = 2 then 8 else 4)) 128', u='u', n='n', t='t'), ['opc', 'sel', 'l'])
