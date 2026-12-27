import ctypes as c
from dataclasses import dataclass
from pathlib import Path
import random
import sys


if not __debug__:
    raise SystemExit("run this oracle with assertions enabled")


class Result(c.Structure):
    _fields_ = [('value', c.c_size_t), ('code', c.c_size_t)]


Event = c.c_size_t * 3
Layout = c.c_size_t * 2
lib = c.CDLL(str(Path(sys.argv[1]).resolve()))
for name in ('spine', 'woven', 'prefix', 'grove'):
    getattr(lib, name).restype = Result
lib.spine.argtypes = [c.c_size_t, c.c_size_t]
lib.woven.argtypes = [c.c_size_t]
lib.grove.argtypes = [c.c_size_t]
lib.prefix.argtypes = [c.c_void_p, c.c_size_t, c.c_void_p, c.c_size_t]
lib.observe.argtypes = [c.c_void_p, c.c_size_t, c.c_void_p, c.c_size_t]
lib.observe.restype = None
lib.observed.restype = c.c_size_t

cases = injected = events = peak = 0
layouts = {
    'bytes': (1, 0),
    'half': (2, 0),
    'word': (4, 0),
    'link': (16, 3),
    'memo': (16, 3),
    'tree': (80, 1023),
    'side': (32, 15),
    'term': (48, 30),
}


class Failure(Exception):
    pass


@dataclass
class Block:
    id: int
    kind: str
    rows: list


def empty(kind):
    return [None] * (layouts[kind][1].bit_count() // 2)


class Trace:
    def __init__(self, fault):
        self.fault = fault
        self.live = set()
        self.events = []
        self.types = [(0, 0)]

    def request(self, kind, count, prior=0):
        assert count > 0
        index = len(self.types)
        self.types.append(layouts[kind])
        if index != self.fault:
            if prior:
                assert prior in self.live
            else:
                self.live.add(index)
        self.events.append((prior, count * layouts[kind][0], len(self.live)))
        if index == self.fault:
            raise Failure(12)
        return prior or index

    def release(self, index):
        self.live.remove(index)
        self.events.append((index, 0, len(self.live)))

    def destroy(self, block):
        if block:
            self.trim(block, 0)
            self.release(block.id)

    def trim(self, block, n):
        while len(block.rows) > n:
            for child in reversed(block.rows.pop()):
                self.destroy(child)

    def allocate(self, kind, n):
        if not n:
            return None
        index = self.request(kind, n)
        rows = [empty(kind) for _ in range(n)] if layouts[kind][1] else []
        return Block(index, kind, rows)

    def resize(self, block, n):
        if n > len(block.rows):
            self.request(block.kind, n, block.id)
            block.rows.extend(empty(block.kind) for _ in range(n - len(block.rows)))
        else:
            self.trim(block, n)

    def run(self, function, args, expected):
        global cases, events, injected, peak
        assert not self.live
        sequence = (Event * len(self.events))()
        metadata = (Layout * (len(self.events) + 1))(*(Layout(*row) for row in self.types))
        lib.observe(sequence, len(sequence), metadata, self.fault)
        result = function(*args)
        assert (result.value, result.code) == expected, (function, self.fault, expected, result.value, result.code)
        assert lib.observed() == len(self.events)
        for i, (event, want) in enumerate(zip(sequence, self.events)):
            assert tuple(event) == want, (function, self.fault, i, tuple(event), want)
            peak = max(peak, want[2])
        cases += 1
        events += len(sequence)
        injected += int(bool(self.fault))
        return len(self.types) - 1


def spine(depth, abort_code, fault, mutual):
    trace = Trace(fault)
    pending = root = 0
    parts = []
    try:
        root = trace.request('tree' if mutual else 'link', 1)
        for _ in range(depth):
            if mutual:
                pending = trace.request('side', 2)
                parts.append(trace.request('tree', 1))
                parts.append(pending)
                pending = 0
            else:
                parts.append(trace.request('link', 1))
        result = (0, abort_code) if abort_code else ((2 if mutual else 1) if depth else 0, 0)
    except Failure as exc:
        result = (0, exc.args[0])
    if pending:
        trace.release(pending)
    for index in parts:
        trace.release(index)
    if root:
        trace.release(root)
    if mutual:
        return trace.run(lib.woven, (depth,), result)
    return trace.run(lib.spine, (depth, abort_code), result)


def grove(mode, fault):
    trace = Trace(fault)

    def identify(node, key):
        node[0] = trace.allocate('bytes', key)
        node[2] = trace.allocate('word', key + 1)

    def plant(node, key):
        identify(node, key)
        node[1] = trace.allocate('tree', 3)
        identify(node[1].rows[0], key + 1)
        identify(node[1].rows[2], key + 2)
        node[3] = trace.allocate('side', 2)
        pair = node[3].rows
        pair[0][0] = trace.allocate('tree', 2)
        identify(pair[0][0].rows[1], key + 3)
        pair[0][1] = trace.allocate('half', key + 4)
        pair[1][1] = trace.allocate('half', key + 5)
        node[4] = trace.allocate('memo', 2)
        node[4].rows[0][0] = trace.allocate('bytes', key + 6)

    roots = None
    try:
        roots = trace.allocate('tree', 3)
        rows = roots.rows
        plant(rows[0], 1)
        plant(rows[2], 10)
        trace.resize(roots, 6)
        source = rows[2][1].rows
        source[0], rows[0][1].rows[1] = empty('tree'), source[0]
        side = rows[2][3].rows[0][0].rows
        side[1], rows[1] = empty('tree'), side[1]
        rows[2], rows[4] = empty('tree'), rows[2]
        if mode == 1:
            raise Failure(53)
        trace.resize(rows[0][1], 1)
        if mode == 2:
            raise Failure(54)
        trace.resize(rows[0][1], 4)
        trace.resize(roots, 2)
        if mode == 3:
            raise Failure(55)
        trace.resize(roots, 5)
        result = (2 + 100 * 113 + 20000 * 4, 0)
    except Failure as exc:
        result = (0, exc.args[0])
    trace.destroy(roots)
    return trace.run(lib.grove, (mode,), result)


def prefix(wire, room, fault):
    trace = Trace(fault)
    stack = None
    answer = b''
    try:
        stack = trace.allocate('term', 1)
        nodes = []
        at = 0
        while at < len(wire):
            tag = wire[at]
            at += 1
            if tag < 128:
                if at + tag > len(wire):
                    raise Failure(22)
                if len(nodes) == len(stack.rows):
                    trace.resize(stack, 2 * len(nodes))
                entry = [trace.allocate('bytes', tag), None]
                need = 1
                data = wire[at-1:at+tag]
                at += tag
            else:
                count = tag - 127
                if count > len(nodes):
                    raise Failure(22)
                args = trace.allocate('term', count)
                args.rows[:] = stack.rows[len(nodes)-count:len(nodes)]
                for i in range(len(nodes)-count, len(nodes)):
                    stack.rows[i] = empty('term')
                selected = nodes[-count:]
                need = max(x[1] + i for i, x in enumerate(reversed(selected)))
                data = bytes([tag]) + b''.join(x[0] for x in selected)
                del nodes[-count:]
                entry = [None, args]
            stack.rows[len(nodes)] = entry
            nodes.append((data, need))
        if len(nodes) != 1:
            raise Failure(22)
        if room < len(wire):
            raise Failure(28)
        value, need = nodes[0]
        if need > len(stack.rows):
            trace.resize(stack, need)
        answer = value
        work = [stack.rows[0]]
        stack.rows[0] = empty('term')
        while work:
            data, children = work.pop()
            if children:
                work.extend(reversed(children.rows))
                children.rows.clear()
            trace.destroy(children)
            trace.destroy(data)
        result = (len(answer), 0)
    except Failure as exc:
        result = (0, exc.args[0])
    trace.destroy(stack)
    out = c.create_string_buffer(b'\xac' * (room + 2), room + 2)
    attempts = trace.run(lib.prefix, (wire, len(wire), c.byref(out, 1), room), result)
    assert out.raw == b'\xac' + answer + b'\xac' * (room + 1 - len(answer))
    return attempts


def skew(depth, fault=0, short=False):
    trace = Trace(fault)
    wire = b'\1A' + b'\1B\x81' * depth
    size = len(wire) - int(short)
    out = c.create_string_buffer(b'\xcc' * size, size)
    right = []
    pairs = []
    root = trace.request('term', 1)
    first = trace.request('bytes', 1)
    trace.request('term', 2, root)
    try:
        for _ in range(depth):
            right.append(trace.request('bytes', 1))
            pairs.append(trace.request('term', 2))
        if short:
            raise Failure(28)
        trace.request('term', depth + 1, root)
        expected = b'\x81' * depth + b'\1A' + b'\1B' * depth
        for block in reversed(pairs):
            trace.release(block)
        trace.release(first)
        for block in right:
            trace.release(block)
        result = (len(wire), 0)
    except Failure as exc:
        expected = b'\xcc' * size
        for block in reversed(right):
            trace.release(block)
        trace.release(first)
        for block in pairs:
            trace.release(block)
        result = (0, exc.args[0])
    trace.release(root)
    trace.run(lib.prefix, (wire, len(wire), out, size), result)
    assert out.raw == expected


rng = random.Random(762153)


def tree(level):
    if not level or rng.randrange(6) < 2:
        n = rng.choice((0, 1, 2, 3, 5, 127))
        return bytes([n]) + rng.randbytes(n)
    arity = rng.randint(1, 4)
    return b''.join(tree(level-1) for _ in range(arity)) + bytes([127 + arity])


def faults(check, *args):
    for n in range(1, check(*args, 0) + 1):
        check(*args, n)


for n in ([32, 30000] if '--deep' in sys.argv else [32]):
    skew(n)
    skew(n, short=True)
    skew(n, fault=2 * n + 3)
    skew(n, fault=2 * n + 4)
for mode in range(4):
    faults(grove, mode)
for mutual in [False, True]:
    for depth in (0, 1, 3, 12, 49):
        for fail in range(2 + depth * (1 + mutual)):
            spine(depth, 0, fail, mutual)
    if '--deep' in sys.argv:
        depth = 60000 if not mutual else 30000
        spine(depth, 0, 0, mutual)
        spine(depth, 0, 60001, mutual)
        if not mutual:
            spine(depth, 73, 0, mutual)
for wire in [
    b'', b'\0', b'\x80', b'\x01', b'\0\0', b'\0\x81', b'\0\0\x81',
    b'\1A' + b'\1B\x81' * 21, b'\0' * 128 + b'\xff', b'\x03a\0b' + b'\x80' * 48,
]:
    faults(prefix, wire, len(wire) + 3)
    faults(prefix, wire, max(0, len(wire) - 1))
for i in range(160):
    wire = tree(4)
    prefix(wire, len(wire), 0)
    prefix(wire, len(wire) - 1, 0)
    prefix(wire[:-1], len(wire), 0)
    if i < 16:
        faults(prefix, wire, len(wire))
print(f'cleanup cases {cases}, fault positions {injected}, allocation events {events}, peak live {peak}')
