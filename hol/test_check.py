import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def check(*texts):
    paths = []
    try:
        for text in texts:
            with tempfile.NamedTemporaryFile("w", suffix=".holproof", delete=False) as f:
                f.write(text)
            paths.append(f.name)
        command = [sys.executable, "-I", os.path.join(HERE, "check.py"), *paths]
        if os.environ.get("PEL_CHECKER"):
            command = [os.environ["PEL_CHECKER"], *paths]
        r = subprocess.run(command, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
    finally:
        for path in paths:
            os.unlink(path)


HEAD = "pel-hol-3\nta bool\n"
FUN = HEAD + "ta fun 0 0\nta fun 0 1\n"

ATTACKS = {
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
        FUN + "v p 0\nb 0 0\nl 1 1\na 2 0\nASSUME 3\ndeftype t mk dest 0\n",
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
    "empty file": (HEAD, "proves nothing"),
    "old format": ("pel-hol-2\nta bool\n", "unknown format"),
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
    "term from an earlier file": ([FACT, HEAD + "REFL 0\n"], "out of range"),
    "constant defined again in a later file": (
        [FACT + "define c 1\n", FACT + "define c 1\n"],
        "already exists",
    ),
}


def attacks():
    for name, (text, why) in ATTACKS.items():
        code, out = check(text)
        assert code == 1 and why in out, f"{name}: {code} {out}"
    for name, (texts, why) in MODULES.items():
        code, out = check(*texts)
        assert code == 1 and why in out, f"{name}: {code} {out}"
    code, out = check(FACT + "lemma a 0 4\n", FACT + "NAMED a\ntheorem good 1 4\n")
    assert code == 1 and "fake" not in out and "T is not the standard definition" in out, out
    print(f"{len(ATTACKS) + len(MODULES)} attacks rejected")


def mutations(path, count):
    lines = open(path).read().split("\n")
    _, good = check("\n".join(lines))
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
        code, out = check("\n".join(bad))
        if code == 1:
            rejected += 1
        else:
            unchanged += 1
            assert code == 0 and out.split("\n")[2:] == statements, f"{lines[at]} -> {parts}"
    print(f"{rejected} mutations rejected, {unchanged} left every statement unchanged")


attacks()
if len(sys.argv) > 1:
    mutations(sys.argv[1], int(sys.argv[2]))
