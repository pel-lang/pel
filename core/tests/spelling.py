from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import re
import subprocess
import sys

CORE = Path(__file__).resolve().parents[1]
LOGIC = CORE / "examples/checker/logic.trace"
HEAD = b"pel-hol-4\n"
END = b"end\n"
TYPES = b"begin\nta bool\nta fun 0 0\n"
BODY = (
    TYPES + b"v x 0\nb 0 0\nl 1 1\nta fun 1 0\nta fun 1 2\n"
    b"c = 3\na 3 2\na 4 2\nREFL 2\ntheorem t 0 5\n"
)
GOOD = HEAD + BODY + END
OTHER = BODY.replace(b"theorem t", b"theorem other")
SHOWN = HEAD + BODY.replace(b"theorem t", b"theorem shown") + END
FAIR = (CORE / "tests/traces/fair.trace").read_bytes()
PROVED = FAIR[len(HEAD) :].split(b"\ndeftype ", 1)[0]
FIRST_TERM = (
    TYPES + b"ta fun 0 1\nc = 2\nb 0 0\nl 1 1\na 0 1\na 3 1\nl 1 4\nv f 1\nREFL 6\n"
    b"INST 0 6 2 6 5\nta fun 1 0\nta fun 1 3\nc = 4\na 7 2\na 8 2\ntheorem f 1 9\n"
)
FIRST_TYPE = (
    b"begin\ntv 'a\nta bool\nta ind\nv x 0\nREFL 0\nINSTTYPE 0 'a 1 'a 2\nv x 1\n"
    b"ABS 1 1\nb 0 1\nta fun 1 1\nl 3 2\nta fun 3 1\nta fun 3 4\nc = 5\na 4 3\na 5 3\n"
    b"theorem x 2 6\n"
)
SECOND = b"b 0 1\nta fun 1 1\nta fun 4 0\nta fun 4 5\nl 4 6\nREFL 7\nc = 6\na 8 7\na 9 7\n"
DEFINED = BODY.replace(b"theorem t 0 5", b"define later 2")
USED = TYPES + b"c later 1\n"
WORDS = {
    b"ta bool": (b"ta", b"ta fun 0"),
    b"v x 0": (b"v x", b"v", b"v x 0 0"),
    b"c = 3": (b"c =", b"c = 3 3"),
    b"b 0 0": (b"b 0", b"b 0 0 0"),
    b"a 3 2": (b"a 3", b"a 3 2 0"),
    b"l 1 1": (b"l 1", b"l 1 1 0"),
    b"REFL 2": (b"REFL", b"REFL 2 0"),
    b"theorem t 0 5": (b"theorem t 0", b"theorem t 0 5 junk", b"theorem"),
}
RULES = (
    b"tv 'a", b"TRANS 0 0", b"COMB 0 0", b"ABS 0 0", b"BETA 0", b"ASSUME 0",
    b"EQMP 0 0", b"DEDUCT 0 0", b"DEF d", b"ABSREP d", b"REPABS d", b"NAMED d",
    b"SEALED 1", b"seal 1 0", b"define d 2",
)
NAMES = {
    "e with an accent": "t\u00e9".encode(),
    "no-break space": "t\u00a0u".encode(),
    "no-break space instead of a blank": "t\u00a00 5\nREFL".encode(),
    "wide blank": "t\u2003u".encode(),
    "zero-width space": "t\u200b".encode(),
    "byte 28": b"t\x1cu",
    "zero byte": b"t\0u",
    "byte 127": b"t\x7f",
    "not UTF-8": b"t\xff",
    "carriage return": b"t\ru",
    "form feed": b"t\x0cu",
}
NUMBERS = (
    b"00", b"01", b"0000000001", b"-0", b"+0", b"0x0", b"1", b"999999999",
    b"1000000000", b"4294967289", b"4294967290", b"4294967295", b"4294967296",
    b"4294967297", b"18446744073709551615", b"18446744073709551616",
    b"18446744073709551617", b"9" * 40, b"0" * 40, b"0.", b"\xd9\xa0",
)


def with_type(theorem, *term):
    line = b" ".join([b"deftype T mk dest", theorem, *term])
    return HEAD + PROVED + b"\n" + line + b"\n" + BODY + END


HIDDEN = (
    b"begin\nta bool\nta fun 0 0\nta fun 0 1\ntv 'h\nta fun 3 3\nta fun 4 0\nta fun 4 5\n"
    b"tv 'k\nta fun 7 7\nta fun 8 0\nta fun 8 9\n"
    b"b 0 3\nl 4 0\nc = 6\na 2 1\na 3 1\nc = 2\nb 0 0\n"
    b"b 0 7\nl 8 7\nc = 10\na 9 8\na 10 8\n%s"
    b"BETA 15\nREFL 5\nCOMB 1 0\nREFL 15\nCOMB 2 3\nEQMP 4 3\nREFL %d\nEQMP 5 6\n"
    b"deftype T mk dest 7 15\n"
)
ONLY_BELOW = HIDDEN % (b"a 5 6\na 12 6\nl 1 13\na 14 4\n", 4)
IN_BOTH = HIDDEN % (b"a 5 4\na 12 4\nl 1 13\na 14 11\n", 4)


def with_use(kind, *arguments):
    line = b" ".join([b"ta T", *arguments])
    return HEAD + kind + b"begin\nta bool\n" + line + b"\n" + OTHER + END


def refused():
    last = GOOD.count(b"\n")
    rows = {
        "nothing": (b"", 1),
        "old format": (GOOD.replace(b"hol-4", b"hol-3"), 1),
        "later format": (GOOD.replace(b"hol-4", b"hol-5"), 1),
        "header without its newline": (HEAD[:-1], 1),
        "header with a blank": (GOOD.replace(b"hol-4\n", b"hol-4 \n"), 1),
        "header with a carriage return": (GOOD.replace(b"hol-4\n", b"hol-4\r\n"), 1),
        "byte order mark": (b"\xef\xbb\xbf" + GOOD, 1),
        "header only": (HEAD, 1),
        "header twice": (HEAD + GOOD, 2),
        "no last newline": (GOOD[:-1], last),
        "no end": (GOOD.removesuffix(END), last - 1),
        "end twice": (GOOD + END, last + 1),
        "a block after the end": (GOOD + OTHER, last + 1),
        "a whole file after the end": (GOOD + HEAD + OTHER + END, last + 1),
        "an empty line after the end": (GOOD + b"\n", last + 1),
        "a zero byte after the end": (GOOD + b"\0", last + 1),
        "end with a word": (GOOD.replace(END, b"end 0\n"), last),
        "end with a blank": (GOOD.replace(END, b"end \n"), last),
        "end in capitals": (GOOD.replace(END, b"END\n"), last),
        "end inside a block": (HEAD + BODY + b"begin\nta bool\n" + END, last + 2),
        "cut inside a block": (HEAD + BODY + b"begin\nta bool\n", last + 1),
        "CR LF": (GOOD.replace(b"\n", b"\r\n"), 1),
        "CR LF after the header": (HEAD + (BODY + END).replace(b"\n", b"\r\n"), 2),
        "CR LF at the theorem": (GOOD.replace(b"t 0 5\n", b"t 0 5\r\n"), last - 1),
        "two blanks": (GOOD.replace(b"theorem t", b"theorem  t"), last - 1),
        "tab": (GOOD.replace(b"theorem t", b"theorem\tt"), last - 1),
        "blank at the start": (GOOD.replace(b"theorem", b" theorem"), last - 1),
        "blank at the end": (GOOD.replace(b"t 0 5", b"t 0 5 "), last - 1),
        "empty line": (GOOD.replace(b"theorem", b"\ntheorem"), last - 1),
        "only a blank": (GOOD.replace(b"theorem", b" \ntheorem"), last - 1),
        "begin with a word": (GOOD.replace(b"begin\n", b"begin 0\n"), 2),
        "another first line": (GOOD.replace(b"pel-hol-4", b"some-text"), 1),
        "a comment first": (b"# a proof\n" + GOOD, 1),
        "a comment in a block": (GOOD.replace(b"REFL", b"# a\nREFL"), last - 2),
        "a harmless word in a block": (GOOD.replace(b"REFL", b"note\nREFL"), last - 2),
        "a harmless word between blocks": (HEAD + BODY + b"note 1\n" + OTHER + END, last),
        "the header in a block": (GOOD.replace(b"REFL", HEAD + b"REFL"), last - 2),
        "the header between blocks": (HEAD + BODY + HEAD + OTHER + END, last),
        "unknown kind": (GOOD.replace(b"REFL", b"REFLX"), last - 2),
        "kind in small letters": (GOOD.replace(b"REFL", b"refl"), last - 2),
        "long kind": (GOOD.replace(b"REFL", b"REFL" * 20), last - 2),
        "rule of the logic file": (GOOD.replace(b"REFL 2", b"ETA 2"), last - 2),
        "one name for two statements": (
            GOOD.replace(END, SECOND + b"theorem t 1 10\n" + END),
            last + 9,
        ),
        "two blanks after a": (GOOD.replace(b"a 3 2", b"a  3 2"), last - 4),
        "two blanks after tv": (GOOD.replace(b"theorem", b"tv  a\ntheorem"), last - 1),
        "a colon for a number": (GOOD.replace(b"t 0 5", b"t 0 :"), last - 1),
        "a slash for a number": (GOOD.replace(b"t 0 5", b"t 0 /"), last - 1),
        "a body of another type": (
            HEAD + b"begin\nta bool\nta ind\nta fun 0 1\nb 0 0\nl 2 0\n" + OTHER + END,
            7,
        ),
        "a constant before its definition": (HEAD + USED + DEFINED + END, 5),
        "a constant that nobody defines": (HEAD + USED + OTHER + END, 5),
        "a parameter that only the member has": (with_use(ONLY_BELOW, b"0"), 41),
        "one parameter too many": (with_use(IN_BOTH, b"0", b"0"), 41),
        "one parameter too few": (with_use(IN_BOTH), 41),
        "type without its term": (with_type(b"8"), 24),
        "type with a word more": (with_type(b"8", b"6", b"6"), 24),
        "type of another term": (with_type(b"8", b"5"), 24),
        "type of a missing term": (with_type(b"8", b"9"), 24),
        "type of a missing theorem": (with_type(b"9", b"6"), 24),
    }
    for line, wrong in WORDS.items():
        at = GOOD[: GOOD.index(b"\n" + line + b"\n") + 1].count(b"\n") + 1
        for text in wrong:
            rows[f"{text.decode()} for {line.decode()}"] = (
                GOOD.replace(b"\n" + line + b"\n", b"\n" + text + b"\n", 1),
                at,
            )
    for line in RULES:
        for text in line.rsplit(b" ", 1)[0], line + b" 0":
            rows[f"{text.decode()} for {line.decode()}"] = (
                GOOD.replace(b"theorem", text + b"\ntheorem"),
                last - 1,
            )
    for line in b"INST 0 0", b"INST", b"INSTTYPE 0 'a", b"INSTTYPE", b"COMPUTE":
        text = GOOD.replace(b"theorem", line + b"\ntheorem")
        rows[line.decode() + " alone"] = text, last - 1
    for name, word in NAMES.items():
        rows["name: " + name] = GOOD.replace(b"theorem t", b"theorem " + word), last - 1
    for word in NUMBERS:
        for old, at in (
            (b"theorem t %s 5", last - 1),
            (b"theorem t 0 %s", last - 1),
            (b"REFL %s", last - 2),
        ):
            if old == b"REFL %s" and word == b"1":
                continue
            plain = re.search(re.escape(old).replace(b"%s", b"[0-9]+"), GOOD)[0]
            rows[f"{old.decode()} with {word!r}"] = (
                GOOD.replace(plain, old.replace(b"%s", word)),
                at,
            )
    for size in range(len(HEAD), len(GOOD)):
        text = GOOD[:size]
        whole = text.count(b"\n") + (not text.endswith(b"\n"))
        rows[f"cut after {size} bytes"] = text, whole
    return rows


def accepted():
    return {
        "good": GOOD,
        "no block": HEAD + END,
        "two blocks": HEAD + BODY + OTHER + END,
        "a name of all marks": GOOD.replace(b"theorem t", b"theorem " + bytes(range(33, 127))),
        "a long name": GOOD.replace(b"theorem t", b"theorem " + b"t" * 5000),
        "INST without a pair": GOOD.replace(b"theorem", b"INST 0\ntheorem"),
        "INSTTYPE without a pair": GOOD.replace(b"theorem", b"INSTTYPE 0\ntheorem"),
        "a new type": with_type(b"8", b"6"),
        "a block without a closing line": HEAD + b"begin\nta bool\nv p 0\nREFL 0\n" + OTHER + END,
        "a constant after its definition": HEAD + DEFINED + USED + OTHER + END,
        "a type whose member hides a type variable": with_use(ONLY_BELOW),
        "a type with the parameter of its set": with_use(IN_BOTH, b"0"),
        "an empty block": HEAD + b"begin\n" + OTHER + END,
        "entries after a closing line": HEAD + BODY + b"REFL 0\ntheorem u 0 5\n" + END,
        "no first begin": GOOD.replace(b"begin\n", b""),
        "the first pair of INST counts": HEAD + FIRST_TERM + END,
        "the first pair of INSTTYPE counts": HEAD + FIRST_TYPE + END,
        "one name twice, one statement": HEAD + BODY + b"theorem t 0 5\n" + END,
    }


def opening(proof, lines):
    rows = proof.read_bytes().split(b"\n")
    ends = (b"seal", b"define", b"deftype", b"lemma")
    last = max(i for i, x in enumerate(rows[:lines]) if x.split(b" ")[0] in ends)
    return b"\n".join([*rows[: last + 1], END])


def changed(text, count, seed):
    rng = random.Random(seed)
    marks = b" \n\t\r\0\x7f\xff0123456789abcENDR'"
    out = {}
    for i in range(count):
        at = rng.randrange(len(text))
        kind = rng.randrange(4)
        byte = bytes([rng.choice(marks) if kind else rng.randrange(256)])
        rest = text[at + (kind < 3) :]
        out[f"change {i} at {at}: {byte!r}, {kind}"] = text[:at] + byte + rest
        if kind == 1:
            out[f"byte {at} left out"] = text[:at] + rest
    return out


class Receivers:
    def __init__(self, folder, go, natives):
        self.folder = folder
        self.shown = folder / "shown.holproof"
        self.shown.write_bytes(SHOWN)
        self.commands = {
            "Go": [go, "--graph"],
            "Python": [sys.executable, "-IB", CORE.parent / "hol/check.py", "--graph"],
            **{name: [path, "--logic", LOGIC] for name, path in natives.items()},
        }

    def ask(self, name, file):
        command = self.commands[name]
        if "--graph" in command:
            listing = file.with_suffix(".list")
            listing.write_text(
                "".join(json.dumps([str(p)]) + "\n" for p in (self.shown, file))
            )
            command = [*command, listing]
        else:
            command = [*command, self.shown, file]
        run = subprocess.run(command, capture_output=True, timeout=300)
        said = (run.stdout + run.stderr).decode("utf-8", "replace")
        if run.returncode == 0:
            return 0, None, said
        found = re.search(re.escape(str(file)) + r":(?: line )?(\d+): ", said)
        return run.returncode, found and int(found[1]), said

    def judge(self, texts):
        def one(row):
            number, (name, text) = row
            file = self.folder / f"text{number}.holproof"
            file.write_bytes(text)
            return name, {x: self.ask(x, file) for x in self.commands}

        with ThreadPoolExecutor(8) as pool:
            return dict(pool.map(one, enumerate(texts.items())))
