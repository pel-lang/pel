import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import threading


def claim(k, theorems, label, term):
    k.need(len(theorems) == 1 and theorems[0][0] == label, f"expected {label}")
    k.need(k.thaw(theorems[0][1]) == [term], f"incorrect statement of {label}")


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


def replay(k, binary, sha, *arguments, model=None):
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
        if i >= 8 + pieces:
            data = inspect(k, i - pieces, theorems, data)
        elif i < 8:
            data = inspect(k, i, theorems, data)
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
        except kernel.Bad as e:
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
