import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import threading


def claim(k, theorems, label, term):
    k.need(len(theorems) == 1 and theorems[0][0] == label, f"expected {label}")
    k.need(k.thaw(theorems[0][1]) == [term], f"incorrect statement of {label}")


def layout_equations(k, model):
    k.check_byte_join()
    seq, num = k.ta("bytes"), k.ta("num")

    def symbol(name, ty):
        k.need(k.consts.get(name) == ty, f"unexpected type of {name}")
        return k.const(name, ty)

    zero = symbol("0", num)
    bit0, bit1, suc = (symbol(name, k.fun(num, num)) for name in ("BIT0", "BIT1", "SUC"))
    one = k.app(bit1, zero)
    plus = symbol("+", k.fun(num, num, num))
    extent = symbol("extent", k.fun(seq, num))
    byte = k.const("Byte", k.fun(num, seq, seq))
    n, xs = k.var("n", num), k.var("xs", seq)
    base = k.mk_eq(k.app(extent, k.const("End", seq)), zero)
    step = k.mk_eq(k.app(extent, k.apply(byte, n, xs)), k.apply(plus, k.app(extent, xs), one))
    rules = {
        "extent_def": k.op("/\\", base, k.forall(n, k.forall(xs, step))),
        "plus_one_suc": k.forall(n, k.mk_eq(k.apply(plus, n, one), k.app(suc, n))),
        "arith_suc_0": k.mk_eq(k.app(suc, zero), one),
        "arith_suc_b0": k.forall(n, k.mk_eq(k.app(suc, k.app(bit0, n)), k.app(bit1, n))),
        "arith_suc_b1": k.forall(n, k.mk_eq(k.app(suc, k.app(bit1, n)), k.app(bit0, k.app(suc, n)))),
    }
    for name in ("join_def", *rules):
        k.need(any(name in part.named for part in model), f"missing model equation {name}")
    for name, rule in rules.items():
        k.need(k.thaw(k.named[name]) == [rule], f"incorrect model equation {name}")


def layout_image(k, definition, expected):
    seq, num = k.ta("bytes"), k.ta("num")
    predicate = k.fun(seq, k.BOOL)
    layout = k.fun(predicate, k.BOOL)
    every = k.const("!", layout)
    implies = k.const("==>", k.fun(k.BOOL, k.BOOL, k.BOOL))
    extent = k.const("extent", k.fun(seq, num))
    join = k.const("join", k.fun(seq, seq, seq))
    end = k.const("End", seq)
    items = k.terms.items

    def body(t, ty):
        tag, actual, result = items[t]
        k.need(tag == "l" and actual == ty, "expected a layout binder")
        return result

    def arguments(t, head, count):
        args = []
        for _ in range(count):
            kind, t, value = items[t]
            k.need(kind == "a", "incorrect layout expression")
            args.append(value)
        k.need(t == head, "incorrect layout expression")
        return reversed(args)

    term = body(k.thaw(definition)[0], layout)
    count = 0
    while items[term][:2] == ("a", every):
        term = body(items[term][2], predicate)
        count += 1
    k.need(0 < count and (2 * count + 1) * 4 <= len(expected), "invalid layout gap count")
    gaps = []
    for index in reversed(range(count)):
        condition, term = arguments(term, implies, 2)
        left, right = k.dest_eq(condition)
        gap = k.bound(index, seq)
        k.need(left == k.app(extent, gap), "expected ordered layout extents")
        size = k.cnum(right)
        k.need(size and size % 4 == 0, "invalid layout extent")
        gaps.append((gap, size))

    image, = arguments(term, k.bound(count, predicate), 1)
    data = bytearray()
    used, fixed = 0, False
    while image != end:
        fragment, image = arguments(image, join, 2)
        kind, name, ty = items[fragment]
        if kind == "b":
            k.need(fixed and used < count and gaps[used][0] == fragment, "unexpected layout gap")
            stop = len(data) + gaps[used][1]
            k.need(stop <= len(expected), "layout exceeds the image")
            data.extend(expected[len(data):stop])
            used += 1
            fixed = False
        else:
            k.need(kind == "c" and ty == seq and k.consts.get(name) == seq, "expected a named byte fragment")
            literal = k.byte_list(name)
            k.need(literal and len(literal) % 4 == 0, "invalid layout fragment")
            k.need(len(data) + len(literal) <= len(expected), "layout exceeds the image")
            data.extend(literal)
            fixed = True
    k.need(fixed and used == count, "incomplete layout")
    return bytes(data)


def uses_layout(k, theorems):
    if "layouts" not in k.consts or len(theorems) != 1:
        return False
    term = k.thaw(theorems[0][1])[0]
    tag, head, _ = k.terms.items[term]
    return tag == "a" and k.terms.items[head][:2] == ("c", "layouts")


def layout_claim(k, theorems, label, name):
    predicate = k.fun(k.ta("bytes"), k.BOOL)
    claim(k, theorems, label, k.op("layouts", k.const(name, predicate)))


def inspect(k, i, theorems, data):
    def defined(name):
        k.need(name in k.Stream.cur.defs, f"missing definition of {name}")

    def image(name):
        defined(name)
        return k.byte_list(name)

    if i < 7:
        for name in {
            2: ("conforms", "certified", "invocation"),
            5: ("admitted", "expected", "request"),
            6: (
                "possible",
                "definition_ok",
                "safe_steps",
                "laws",
                "guaranteed",
                "offered",
            ),
        }.get(i, ()):
            defined(name)
        return data
    seq = k.ta("bytes")
    if i == 7:
        claim(k, theorems, "source_valid", k.const("definition_ok", k.BOOL))
    elif i == 10:
        defined("policy")
    elif i in (8, 9, 11):
        label, predicate = {
            8: ("exact_image", "request"),
            9: ("delivered", "guaranteed"),
            11: ("applies", "policy"),
        }[i]
        claim(k, theorems, label, k.op(predicate, k.const("body", seq)))
        if i == 8:
            data = image("body")
    else:
        level, part = divmod(i - 12, 3)
        policy = f"policy{level + 1}"
        if part == 0:
            defined(policy)
        elif part == 1:
            front = f"front{level + 1}"
            before = f"policy{level}" if level else "policy"
            target = k.var("target", seq)
            joined = k.apply(
                k.const("join", k.fun(seq, seq, seq)), k.const(front, seq), target
            )
            rule = k.op("==>", k.op(before, target), k.op(policy, joined))
            claim(k, theorems, f"transforms{level + 1}", k.forall(target, rule))
            prefix = image(front)
            k.need(prefix and len(prefix) % 4 == 0, "invalid caller image")
            data = prefix + data
        else:
            name = f"image{level + 1}"
            claim(
                k, theorems, f"assembled{level + 1}", k.op(policy, k.const(name, seq))
            )
            k.need(image(name) == data, "unexpected composition of images")
    return data


def context(prior, pieces):
    if 8 <= len(prior) <= 8 + pieces:
        return prior[:6] + prior[8:]
    if len(prior) < 8:
        return prior
    logical = prior[:8] + prior[8 + pieces :]
    n = len(logical)
    if n == 10 or (n >= 12 and n % 3 == 0):
        return prior[:5]
    if n >= 13 and n % 3 == 1:
        policies = [logical[10], *logical[12::3]]
        return prior[:5] + policies[-2:]
    return prior


def check_process(k, request, image):
    path, identity, name = request
    spec = importlib.util.spec_from_file_location("linked", Path(__file__).with_name("linked.py"))
    linked = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(linked)
    data = Path(path).read_bytes()
    k.need(hashlib.sha256(data).hexdigest() == identity, "wrong executable digest")
    size, end = linked.process_layout(data)
    at = linked.elf(data, name.encode("ascii"), len(image))
    k.need(at == linked.TEXT and data[at:end] == image, "unproved Linux body")
    k.need("linux_room" in k.Stream.cur.defs and "prologue" in k.Stream.cur.defs, "missing Linux entry")
    room = k.cnum(k.thaw(k.Stream.cur.defs["linux_room"])[0])
    k.need(room == size, "unproved Linux room")
    k.need(data[linked.START:at] == k.byte_list("prologue") + b"\x01\0\0\xd4", "unproved Linux entry")


def replay(k, binary, sha, *arguments, model=None):
    process = None
    if arguments and arguments[0] == "--process":
        k.need(len(arguments) >= 5, "incomplete process request")
        process = arguments[1:4]
        arguments = arguments[4:]
    pieces = 0
    if arguments[0] == "--pieces":
        pieces = int(arguments[1])
        arguments = arguments[2:]
        k.need(0 < pieces <= 48, "invalid piece count")
    paths = arguments[::2]
    count = len(paths) - pieces
    k.need(
        len(paths) * 2 == len(arguments)
        and (count == 10 or 12 <= count <= 36 and count % 3 == 0),
        "invalid proof count",
    )
    if process:
        k.need(count == 10, "a process needs a direct execution proof")
    expected = Path(binary).read_bytes()
    k.need(
        0 < len(expected) < 1 << 20
        and len(expected) % 4 == 0
        and hashlib.sha256(expected).hexdigest() == sha,
        "invalid executable image",
    )
    parts = []
    if model is not None:
        required, identities, saved = model
        k.need(count == required, "wrong proof count for this replay worker")
        k.need(arguments[1:10:2] == identities, "wrong replay model")
        for i, delta in enumerate(saved):
            h = hashlib.sha256()
            with open(paths[i], "rb") as proof:
                while block := proof.read(1 << 20):
                    h.update(block)
            k.need(h.hexdigest() == identities[i], f"changed proof {paths[i]}")
            parts.append(delta)
    data = b""
    layouts = None
    for i in range(len(parts), len(paths)):
        path, identity = paths[i], arguments[2 * i + 1]
        k.enter(context(parts, pieces))
        k.Stream.cur = k.Delta()
        theorems, info = [], {}
        k.read(path, theorems, set(), info)
        k.need(
            info["digest"] == identity,
            f"changed proof {path}",
        )
        k.Stream.cur.named.update(info["fresh"])
        k.clear_terms()
        k.check_logic()
        if i == 8 + pieces and uses_layout(k, theorems):
            k.need(count == 10 and not process, "layouts require a direct execution proof")
            layouts = k.Stream.cur.defs.get("layouts")
            k.need(layouts is not None, "the candidate must define layouts")
            layout_claim(k, theorems, "exact_image", "request")
            layout_equations(k, parts[:5])
            data = layout_image(k, layouts, expected)
        elif i == 9 + pieces and layouts is not None:
            k.need(k.defs.get("layouts") == layouts, "different layout definition")
            layout_claim(k, theorems, "delivered_layout", "guaranteed")
        elif i >= 8 + pieces:
            data = inspect(k, i - pieces, theorems, data)
        elif i < 8:
            data = inspect(k, i, theorems, data)
        if i == 6 and process:
            check_process(k, process, expected)
        parts.append(k.Stream.cur)
        k.Stream.cur = None
    k.need(data == expected, "the proof establishes a different image")
    return tuple(parts[:5])


def serve(k, identities, required):
    k.need(len(identities) == 5, "expected five model proofs")
    saved = ()
    for line in sys.stdin:
        hits = len(saved)
        try:
            args = json.loads(line)
            k.need(
                isinstance(args, list) and len(args) >= 4 and all(isinstance(a, str) for a in args),
                "invalid replay request",
            )
            saved = replay(k, *args, model=(required, identities, saved))
        except (k.Bad, OSError, ValueError) as error:
            saved = ()
            reply = {"Error": str(error)}
        else:
            reply = {"Checked": args, "ModelHits": hits}
        finally:
            k.Stream.cur = None
            k.clear_terms()
            k.enter(())
        print(json.dumps(reply), flush=True)


def main():
    spec = importlib.util.spec_from_file_location("hol", sys.argv[1])
    kernel = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(kernel)
    succeeded = []

    def run():
        try:
            if sys.argv[2] in ("--serve", "--serve-execution"):
                required = 10 if sys.argv[2] == "--serve-execution" else 12
                serve(kernel, tuple(sys.argv[3:]), required)
            else:
                replay(kernel, *sys.argv[2:])
        except (kernel.Bad, ValueError, OSError) as e:
            print(f"rejected: {e}", file=sys.stderr)
        else:
            succeeded.append(True)

    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 << 20)
    worker = threading.Thread(target=run)
    worker.start()
    worker.join()
    return 0 if succeeded else 1


if __name__ == "__main__":
    sys.exit(main())
