import json
import os
import random
import subprocess
import sys
import tempfile
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def checker():
    if os.environ.get("PEL_CHECKER"):
        return [os.environ["PEL_CHECKER"]]
    return [sys.executable, "-I", os.path.join(HERE, "check.py")]


def run(paths, graph, deps=None):
    if not graph:
        r = subprocess.run(checker() + paths, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
    with tempfile.NamedTemporaryFile("w", suffix=".list", delete=False) as f:
        for i, p in enumerate(paths):
            used = paths[:i] if deps is None else [paths[j] for j in deps[i]]
            row = [p] + used
            f.write((json.dumps(row) if " " in p else " ".join(row)) + "\n")
    try:
        r = subprocess.run(checker() + ["--graph", f.name], capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
    finally:
        os.unlink(f.name)


def check(*texts, graph=False, deps=None, prefix="tmp", end="end\n"):
    paths = []
    try:
        for text in texts:
            with tempfile.NamedTemporaryFile("w", prefix=prefix, suffix=".holproof", delete=False) as f:
                f.write(text + end)
            paths.append(f.name)
        return run(paths, graph, deps)
    finally:
        for path in paths:
            os.unlink(path)


def changing(first, second, graph=False):
    folder = tempfile.mkdtemp()
    fifo = os.path.join(folder, "t.holproof")
    os.mkfifo(fifo)

    def serve():
        for text in (first, second):
            try:
                with open(fifo, "w") as f:
                    f.write(text + "end\n")
            except BrokenPipeError:
                pass
            time.sleep(0.5)

    writer = threading.Thread(target=serve, daemon=True)
    writer.start()
    try:
        return run([fifo], graph)
    finally:
        while writer.is_alive():
            os.close(os.open(fifo, os.O_RDONLY | os.O_NONBLOCK))
            writer.join(0.1)
        os.unlink(fifo)
        os.rmdir(folder)


HEAD = "pel-hol-4\nta bool\n"
FUN = HEAD + "ta fun 0 0\nta fun 0 1\n"

POLY = (
    "pel-hol-4\ntv 'x\nta bool\nta ind\nta fun 0 0\nta fun 1 1\nta fun 2 2\n"
    "ta fun 4 1\nta fun 4 6\nta fun 5 1\nta fun 5 8\nb 0 0\nl 3 0\nREFL 1\n"
    "INSTTYPE 0 'x 1\nINSTTYPE 0 'x 2\n"
)

ATTACKS = {
    "different substitution on the same type": (POLY + "TRANS 1 2\n", "the middle terms differ"),
    "lambda body numbers reused with different types after begin": (
        FUN + "b 0 0\nl 1 0\nbegin\nta bool\nta fun 0 0\nb 0 1\nl 1 0\n",
        "ill-typed",
    ),
    "index reused with the wrong type after begin": (
        FUN + "b 0 0\nl 1 0\nbegin\nta bool\nta fun 0 0\nta fun 1 0\nv f 2\nb 0 1\na 0 1\nl 1 2\n",
        "wrong type",
    ),
    "a reused equality cannot change its second operand": (
        FUN + "v x 0\nREFL 0\nbegin\nta bool\nta fun 0 0\nta fun 0 1\nv x 0\nv y 0\nc = 2\na 2 0\na 3 1\nREFL 0\ntheorem bad 0 4\n",
        "the statement differs",
    ),
    "application numbers reused with different types after begin": (
        FUN + "v f 1\nv x 0\na 0 1\nbegin\nta bool\nta fun 0 0\nv f 1\nv y 1\na 0 1\n",
        "ill-typed application",
    ),
    "different instance of a previously checked constant": (
        FUN + "c = 2\nbegin\nta bool\nta fun 0 0\nc = 1\n",
        "bad constant =",
    ),
    "loose variable": (HEAD + "b 0 0\nASSUME 0\n", "loose"),
    "free in hypothesis": (
        FUN + "v p 0\nv q 0\nc = 2\na 2 0\na 3 1\nASSUME 4\nABS 0 0\n",
        "free in a hypothesis",
    ),
    "wrong binder type": (FUN + "b 0 1\nl 1 0\n", "ill-typed"),
    "binder type lie": (
        FUN + "ta fun 1 0\nv f 3\nb 0 1\na 0 1\nl 1 2\n",
        "wrong type",
    ),
    "ill-typed application": (HEAD + "v p 0\na 0 0\n", "expected a function type"),
    "free variable in definition": (HEAD + "v p 0\ndefine c 0\n", "free variables"),
    "hidden type variable": (
        FUN
        + "tv 'a\nta fun 3 3\nta fun 4 0\nta fun 4 5\nb 0 3\nl 4 0\nc = 6\na 2 1\na 3 1\ndefine c 4\n",
        "hides a type variable",
    ),
    "fake logic": (FUN + "b 0 0\nl 1 0\ndefine T 1\nAXIOM select\n", "not the standard"),
    "axiom without logic": (HEAD + "AXIOM infinity\n", "not the standard"),
    "unknown axiom": (HEAD + "AXIOM false\n", "not the standard"),
    "witness with hypothesis": (
        FUN + "v p 0\nb 0 0\nl 1 1\na 2 0\nASSUME 3\ndeftype t mk dest 0 3\n",
        "has hypotheses",
    ),
    "theorem with hypothesis": (HEAD + "v p 0\nASSUME 0\ntheorem bad 0 0\n", "has hypotheses"),
    "different statement": (
        FUN + "v p 0\nREFL 0\ntheorem bad 0 0\n",
        "the statement differs",
    ),
    "bad transitivity": (
        FUN + "v p 0\nv q 0\nREFL 0\nREFL 1\nTRANS 0 1\n",
        "middle terms differ",
    ),
    "ill-typed substitution": (
        FUN + "v p 0\nv f 1\nREFL 0\nINST 0 0 1\n",
        "types differ",
    ),
    "free variable in theorem": (
        FUN + "v p 0\nREFL 0\nc = 2\na 1 0\na 2 0\ntheorem bad 0 3\n",
        "has free variables",
    ),
    "constant that looks like a number": (
        FUN + "b 0 0\nl 1 0\ndefine 42 1\nc 42 1\nta fun 1 0\nta fun 1 3\nc = 4\nREFL 2\na 3 2\na 4 2\ntheorem bad 0 5\n",
        "could mislead a reader",
    ),
    "constant that looks like a bound variable": (
        FUN + "b 0 0\nl 1 0\ndefine x0 1\nc x0 1\nta fun 1 0\nta fun 1 3\nc = 4\nREFL 2\na 3 2\na 4 2\ntheorem bad 0 5\n",
        "could mislead a reader",
    ),
    "unknown type": (HEAD + "ta nothing\n", "bad type"),
    "forward reference": (HEAD + "EQMP 0 1\n", "out of range"),
    "negative reference": (HEAD + "v p -1\n", "negative"),
    "file without a theorem": ("pel-hol-4\n", "proves nothing"),
    "old format": ("pel-hol-3\nta bool\n", "line 1: the old format pel-hol-3, make the proof again (expected pel-hol-4)"),
    "type of another statement": (
        FUN + "ta fun 1 0\nta fun 1 3\nv p 0\nb 0 0\nl 1 1\nc = 4\na 3 2\na 4 2\nREFL 2\ndeftype t mk dest 0 4\n",
        "the statement differs",
    ),
    "sealed theorem keeps its hypotheses": (
        HEAD + "v p 0\nASSUME 0\nseal 1 0\nbegin\nta bool\nv p 0\nSEALED 1\ntheorem bad 0 0\n",
        "has hypotheses",
    ),
    "sealed hypothesis still blocks ABS": (
        FUN
        + "v p 0\nv q 0\nc = 2\na 2 0\na 3 1\nASSUME 4\nseal 1 0\n"
        + "begin\nta bool\nv p 0\nSEALED 1\nABS 0 0\n",
        "free in a hypothesis",
    ),
    "unknown seal": (HEAD + "SEALED 1\n", "unknown sealed theorem"),
    "seal used before it is made": (
        HEAD + "SEALED 1\nv p 0\nREFL 0\nseal 1 1\n",
        "unknown sealed theorem",
    ),
    "seal replaced": (
        HEAD + "v p 0\nREFL 0\nASSUME 0\nseal 1 0\nseal 1 1\n",
        "already sealed",
    ),
    "seal of a missing theorem": (HEAD + "seal 1 0\n", "out of range"),
    "term from an earlier block": (HEAD + "v p 0\nbegin\nREFL 0\n", "out of range"),
    "type from an earlier block": (HEAD + "begin\nv p 0\n", "out of range"),
    "theorem from an earlier block": (
        HEAD + "v p 0\nREFL 0\nbegin\nseal 1 0\n",
        "out of range",
    ),
    "constant defined again in a later block": (
        FUN
        + "b 0 0\nl 1 0\ndefine c 1\nbegin\nta bool\nta fun 0 0\nb 0 0\nl 1 0\ndefine c 1\n",
        "already exists",
    ),
    "fake logic in an earlier block": (
        FUN + "b 0 0\nl 1 0\ndefine T 1\nbegin\nAXIOM select\n",
        "not the standard",
    ),
}

LOOP = FUN + "ta fun 1 0\nta fun 1 3\nv p 0\nb 0 0\nl 1 1\nc = 4\na 3 2\na 4 2\ndefine tt 5\nc tt 0\ndefine lp 6\nc lp 0\nREFL 7\n"

ATTACKS.update({
    "compute that does not stop": (LOOP + "COMPUTE 7 0 1 0 0\n", "too deep"),
    "compute of a free variable": (LOOP + "COMPUTE 0 0 1 0 0\n", "free variable"),
    "compute with an assumed equation": (LOOP + "c = 2\na 8 7\na 9 6\nASSUME 10\nCOMPUTE 7 0 1 1 0\n", "has hypotheses"),
    "compute with a false characteristic theorem": (LOOP + "COMPUTE 7 1 0 0 0\n", "not a characteristic theorem"),
    "compute with a constant that has no equation": (LOOP + "COMPUTE 7 0 0 0\n", "neither built in nor given"),
    "compute with a missing count": (LOOP + "COMPUTE 7 0 1 0\n", "too few"),
    "compute with extra words": (LOOP + "COMPUTE 7 0 1 0 0 5\n", "too many"),
    "compute with an equation used as a constructor": (LOOP + "COMPUTE 7 0 1 0 1 7\n", "truth value"),
})

ANY = HEAD + "tv 'a\nta fun 1 0\nta fun 2 1\nta fun 1 2\nc = 4\nb 0 1\na 0 1\na 2 1\nl 2 3\nc @ 3\na 5 4\n"
BUILTIN = ("0", "SUC", "BIT0", "BIT1", "+", "*", "DIFF", "DIV", "MOD", "<", "<=", "T", "F", "/\\", "\\/", "~", "COND")

ATTACKS.update({
    f"compute with {name} at any type": (ANY + f"define {name} 6\nc {name} 0\nCOMPUTE 7 0 0 0\n", "another type than its laws")
    for name in BUILTIN
})

FACT = HEAD + "ta fun 0 0\nta fun 1 0\nta fun 1 2\nb 0 0\nl 1 0\nREFL 1\nc = 3\na 2 1\na 3 1\n"

MODULES = {
    "lemma that is not proved anywhere": ([FACT + "theorem a 0 4\n", HEAD + "NAMED b\n"], "not proved in an earlier"),
    "lemma from a later file": (
        [HEAD + "NAMED a\n", FACT + "lemma a 0 4\n"],
        "not proved in an earlier",
    ),
    "lemma from the same file": ([FACT + "lemma a 0 4\nNAMED a\n"], "not proved in an earlier"),
    "shown theorem used as a lemma": (
        [FACT + "theorem a 0 4\n", HEAD + "NAMED a\n"],
        "not proved in an earlier",
    ),
    "lemma replaced by a later file": (
        [FACT + "lemma a 0 4\n", FACT + "lemma a 0 4\n"],
        "already proved",
    ),
    "lemma with a hypothesis": ([HEAD + "v p 0\nASSUME 0\nlemma a 0 0\n"], "has hypotheses"),
    "lemma with a different statement": (
        [FACT + "lemma a 0 4\n", HEAD + "v p 0\nNAMED a\ntheorem bad 0 0\n"],
        "the statement differs",
    ),
    "seal from an earlier file": (
        [FACT + "seal 1 0\n", HEAD + "SEALED 1\n"],
        "unknown sealed theorem",
    ),
    "term from an earlier file": ([FACT + "seal 99 0\n", HEAD + "REFL 0\n"], "out of range"),
    "constant defined again in a later file": (
        [FACT + "define c 1\n", FACT + "define c 1\n"],
        "already exists",
    ),
}


SEALS = "v p 0\nREFL 0\nseal 1 0\nbegin\nta bool\n"

STREAM = {
    "seal id used again after its last use": (HEAD + SEALS + "v p 0\nSEALED 1\nREFL 0\nseal 1 1\n", "already sealed"),
    "seal id used again before its last use": (HEAD + SEALS + "v p 0\nREFL 0\nseal 1 0\nbegin\nSEALED 1\n", "already sealed"),
    "end inside a block": (FACT + "theorem a 0 4\nbegin\nta bool\nv p 0\n", "ends inside a block"),
    "a line after the end": (FACT + "theorem a 0 4\nend\nbegin\nta bool\nv p 0\nREFL 0\nseal 1 0\n", "a line after the last line"),
    "a second end": (FACT + "theorem a 0 4\nend\n", "a line after the last line"),
    "sealed theorem with another statement": (
        HEAD + SEALS + "ta fun 0 0\nta fun 0 1\nv q 0\nc = 2\na 1 0\na 2 0\nSEALED 1\ntheorem bad 0 2\n",
        "the statement differs",
    ),
    "one name for two statements": (
        FACT + "theorem a 0 4\nb 0 1\nta fun 1 1\nta fun 4 0\nta fun 4 5\nl 4 5\nREFL 6\nc = 6\na 7 6\na 8 6\ntheorem a 1 9\n",
        "a names another statement in this file",
    ),
    "sealed theorem from a dropped block": (HEAD + SEALS + "SEALED 2\n", "unknown sealed theorem"),
}

CUT = {
    "last line cut": (FACT + "theorem a 0 4", "the last line has no newline"),
    "last line cut in a number": (FACT + "theorem a 0 4\nbegin\nta bo", "the last line has no newline"),
    "end cut": (FACT + "theorem a 0 4\nend", "the last line has no newline"),
    "file cut inside a block": (FACT + "theorem a 0 4\nbegin\nta bool\nv p 0\n", "has no last line `end`"),
    "file cut after a block": (FACT + "theorem a 0 4\n", "has no last line `end`"),
    "file cut after the header": ("pel-hol-4\n", "has no last line `end`"),
    "empty file": ("", "line 1: unknown format"),
}

CHANGED = {
    "a use after the last use the first pass saw": (
        HEAD + SEALS + "SEALED 1\nseal 2 0\nbegin\nta bool\nv p 0\nREFL 0\nseal 3 0\n",
        HEAD + SEALS + "SEALED 1\nseal 2 0\nbegin\nta bool\nv p 0\nSEALED 1\nseal 3 0\n",
        "used after the last use the first pass saw",
    ),
    "a file that changes between the two passes": (
        HEAD + SEALS + "SEALED 1\nseal 2 0\n",
        HEAD + SEALS + "SEALED 1\nseal 3 0\n",
        "the file changed while it was read",
    ),
}

GRAPH = {
    "constant of a file that is not a dependency": (
        [FACT + "define c 1\n", HEAD + "ta fun 0 0\nc c 1\n"],
        [[], []],
        "bad constant c",
    ),
    "lemma of a file that is not a dependency": (
        [FACT + "lemma a 0 4\n", FACT + "lemma b 0 4\n", HEAD + "NAMED a\n"],
        [[], [], [1]],
        "not proved in an earlier file",
    ),
    "the same constant in two dependencies": (
        [FACT + "define c 1\n", FACT + "define c 1\n", HEAD + "REFL 0\n"],
        [[], [], [0, 1]],
        "c is defined in two files",
    ),
    "the same lemma in two dependencies": (
        [FACT + "lemma a 0 4\n", FACT + "lemma a 0 4\n", HEAD],
        [[], [], [0, 1]],
        "a is proved in two files",
    ),
    "a file that uses itself": ([HEAD], [[0]], "use each other"),
    "a file after a rejected dependency": (
        [HEAD + "AXIOM false\n", FACT + "lemma a 0 4\n"],
        [[], [0]],
        "which was rejected",
    ),
}

BIG = (
    "ta bool\nta ind\nta fun 1 0\nta fun 1 2\nta fun 2 1\n"
    + "b 0 1\nc = 3\na 1 0\na 2 0\nl 2 3\nc @ 4\na 5 4\ndefine k 6\nc k 1\ndefine f 7\n"
    + "a 2 7\nl 2 8\na 5 9\ndefine h 10\n"
    + "begin\nta bool\nta ind\nc f 1\nc k 1\nDEF f\nCOMPUTE 0 0 1 0 1 1\nseal 1 1\n"
)


def big(blocks, result):
    parts = ["pel-hol-4\n", BIG]
    for j in range(2, blocks + 2):
        parts.append(f"begin\nta bool\nv p 0\nREFL 0\n" + (f"SEALED {j - 1}\n" if j > 2 else "") + f"seal {j} 0\n")
    parts.append(f"begin\nta bool\nta ind\nta fun 1 0\nta fun 1 2\nc f 1\nc {result} 1\nc = 3\na 2 0\na 3 1\nSEALED 1\ntheorem t 0 4\n")
    return "".join(parts)


def expect(code, out, why, name):
    assert code == 1 and why in out, f"{name}: {code} {out[-2000:]}"


def attacks():
    count = 0
    for graph in (False, True):
        for name, (text, why) in {**ATTACKS, **STREAM}.items():
            code, out = check(text, graph=graph)
            if why == "proves nothing" and graph:
                assert code == 0, out
                continue
            expect(code, out, why, name)
            count += 1
        for name, (text, why) in CUT.items():
            code, out = check(text, graph=graph, end="")
            expect(code, out, why, name)
            count += 1
        for name, (texts, why) in MODULES.items():
            code, out = check(*texts, graph=graph)
            expect(code, out, why, name)
            count += 1
        for name, (first, second, why) in CHANGED.items():
            code, out = changing(first, second, graph=graph)
            expect(code, out, why, name)
            count += 1
        code, out = check(FACT + "lemma a 0 4\n", FACT + "NAMED a\ntheorem good 1 4\n", graph=graph)
        if graph:
            assert code == 0 and " good: ((\\x0. x0) = (\\x0. x0))" in out, out
        else:
            assert code == 1 and "fake" not in out and "T is not the standard definition" in out, out
    code, out = check(FACT + "lemma a 0 4\n", FACT + "NAMED a\ntheorem good 1 4\n",
                      graph=True, prefix='proof "∀∃" ')
    assert code == 0 and " good: ((\\x0. x0) = (\\x0. x0))" in out, out
    for name, (texts, deps, why) in GRAPH.items():
        code, out = check(*texts, graph=True, deps=deps)
        expect(code, out, why, name)
        count += 1
    code, out = check(FACT + "lemma a 0 4\n", FACT + "lemma b 0 4\n", HEAD + "NAMED b\n", graph=True, deps=[[], [], [1]])
    assert code == 1 and "ends inside a block" in out and "not proved" not in out, out
    twins = POLY + (
        "b 0 1\nl 4 2\nc = 7\na 4 3\na 5 3\ntheorem boolean 1 6\n"
        "b 0 2\nl 5 7\nc = 9\na 9 8\na 10 8\ntheorem other 2 11\n"
    )
    code, out = check(twins, graph=True)
    assert code == 0 and " boolean: " in out and " other: " in out, out
    shifted = FACT.replace("REFL 1\n", "v other 0\nREFL 1\n").replace(
        "a 2 1\na 3 1\n", "a 3 1\na 4 1\n")
    both = FACT + "seal 7 0\nbegin\n" + shifted.removeprefix("pel-hol-4\n")
    both += "SEALED 7\nTRANS 0 1\ntheorem reset 2 5\n"
    for parts in [(both,), (FACT + "lemma a 0 4\n", shifted + "NAMED a\nTRANS 0 1\ntheorem reset 2 5\n")]:
        code, out = check(*parts, graph=True)
        assert code == 0 and " reset: ((\\x0. x0) = (\\x0. x0))" in out, out
    prefix = "pel-hol-4\n" + BIG
    before = prefix.removesuffix("seal 1 1\n")
    conflict = "begin\nta bool\nta ind\nc f 1\nc f 1\nDEF f\nCOMPUTE 0 0 1 0 1 1\nseal 2 1\n"
    for graph in (False, True):
        for parts, why in [
            ([before + "v y 1\nCOMPUTE 2 0 1 0 1 1\nseal 1 2\n"], "free variable"),
            ([before + "COMPUTE 0 0 1 0 1 0\nseal 1 2\n"], "given twice"),
            ([before + "COMPUTE 0 0 1 0 1 1 0\nseal 1 2\n"], "too many"),
            ([before + "COMPUTE 0 0 0 1 1\nseal 1 2\n"], "neither built in nor given"),
            ([prefix + conflict], "given twice"),
            ([prefix, "pel-hol-4\n" + conflict], "given twice"),
        ]:
            code, out = check(*parts, graph=graph)
            expect(code, out, why, "changed compute input or table")
            count += 1
    repeated = big(0, "k").replace("seal 1 1\n", "COMPUTE 1 0 1 0 1 1\nCOMPUTE 0 0 1 0 1 1\nseal 1 3\n")
    code, out = check(repeated, graph=True)
    assert code == 0 and " t: (f = k)" in out, out
    code, out = check(big(50000, "k"), graph=True)
    kept = int(out.split(" sealed kept at most")[0].split(" ")[-1])
    assert code == 0 and kept <= 3 and " t: (f = k)" in out, out
    forged = big(50000, "h")
    code, out = check(forged)
    expect(code, out, f"line {forged.count(chr(10))}: theorem: the statement differs", "forged compute result")
    count += 1
    print(f"{count} attacks rejected")


def sealed_references():
    proof = "seal 4095 0\nseal 4096 0\nbegin\nbegin\n"
    proof += FACT.removeprefix("pel-hol-4\n")
    proof += "seal 999999999 0\nSEALED 4095\nSEALED 4096\nSEALED 999999999\n"
    proof += "TRANS 1 2\nTRANS 4 3\ntheorem across 5 4\n"
    for marker in ("beg", "SEALED 409", "SEALED 999999999"):
        split = proof.index(marker) + len(marker)
        width = (1 << 16) - len(FACT + "v  0\n") - split
        text = FACT + "v " + "p" * width + " 0\n" + proof
        code, out = check(text, graph=True)
        assert code == 0 and " across: " in out, out
    for bad in ("04095", "+4095", "4095_", "1000000000"):
        code, out = check(FACT + f"seal 4095 0\nSEALED {bad}\n", graph=True)
        expect(code, out, "is not a number", bad)


def mutations(path, count):
    lines = open(path).read().split("\n")
    _, good = check("\n".join(lines), end="")
    statements = good.split("\n")[2:]
    rules = ("TRANS", "COMB", "EQMP", "DEDUCT", "INST", "BETA", "ABS", "COMPUTE", "a", "l", "b", "theorem", "seal", "SEALED")
    places = [i for i, l in enumerate(lines) if l.split(" ")[0] in rules]
    rand = random.Random(7)
    rejected = unchanged = 0
    for _ in range(count):
        at = rand.choice(places)
        parts = lines[at].split(" ")
        numbers = [i for i, p in enumerate(parts) if i > 0 and p.isdigit()]
        k = rand.choice(numbers)
        parts[k] = str(max(0, int(parts[k]) + rand.choice([-2, -1, 1])))
        bad = lines[:at] + [" ".join(parts)] + lines[at + 1 :]
        code, out = check("\n".join(bad), end="")
        if code == 1:
            rejected += 1
        else:
            unchanged += 1
            assert code == 0 and out.split("\n")[2:] == statements, f"{lines[at]} -> {parts}"
    print(f"{rejected} mutations rejected, {unchanged} left every statement unchanged")


attacks()
sealed_references()
if len(sys.argv) > 1:
    mutations(sys.argv[1], int(sys.argv[2]))
