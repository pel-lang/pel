import argparse
import atexit
import contextlib
import fcntl
import functools
import hashlib
import json
import os
import queue
from itertools import islice
from pathlib import Path
import re
import shutil
import signal
import stat
import struct
import subprocess
import sys
import tempfile
import time
import threading
from collections import OrderedDict
from dataclasses import dataclass, replace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import switches
from workplace import workplace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
JOBS = 3
PIECE = "piece{:02}"
CONTRACT = ("reference.thy", "demands.thy", "source.thy")
WHOLE = {"prove": "whole", "split": "whole-split", "traversal": "whole-traversal"}
SCRIPTS = ("candidate.thy", "pieces.thy", "pieces.txt")
ROLES = ("Reference", "Demands", "Source", "Candidate", "Delivery", "Policy", "Client")
LAYER = ("Policy", "Caller", "Assembly")
MODEL = ("base", "arm", "machine", "decoding", "bridge")
CREW = "piece"
BASE = ("bool", "num", "tree", "arith", "pel", "borrow")


class Rejected(Exception):
    def __init__(self, text, inner=""):
        super().__init__(text)
        self.inner = inner

    @property
    def internal(self):
        return INTERNAL in str(self)

    @property
    def whole(self):
        return "\n".join(filter(None, [str(self), self.inner]))


class OpenCondition(Rejected):
    pass


FRAME = r"spec_\w+_(?:same|tests|near|when|move\d+)"
UNFIT = (
    (
        "interface",
        r"\|- never_moves_sp ",
        "a word of the machine code or of its tables would move the stack pointer, 'stack 0' does not allow that",
    ),
    (
        "interface",
        r"\b(instance|same_\w+|page_\w+):",
        "the source does not establish the selected contract",
    ),
    ("fold", "transition:", "cannot prove the fold transition"),
    ("prefix", "covers:", "cannot prove each step consumes a valid segment"),
    ("prefix", "boundaries:", "cannot prove the result ends a maximal prefix"),
)
DAMAGED = "the proof does not prove this contract, or it is damaged"
INTERNAL = "internal error, please report"
FAULT = r"cannot match types|unknown |free variables|already exists|is taken|unexpected |: expected "
AWAY = "this looks like a gap in the prover, not like a mistake in the program; say the same in another way, for example with a 'spec fn', and please report it"
OTHER = (
    "the given machine code does not do what the source says, or the prover has a gap"
)


class Refused(Rejected):
    pass


class Unplaced(Rejected):
    scripts = {}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stamp(path):
    h = hashlib.sha256()
    with open(path, "rb") as stream:
        while block := stream.read(1 << 20):
            h.update(block)
    return h.hexdigest()


def frozen(value):
    return None if value is None else bytes(value)


def choice(policy, prefix, interface, fold):
    if sum(item is not None for item in (policy, prefix, interface, fold)) > 1:
        raise Rejected("choose one interface, policy, prefix or fold relation")
    relation = None
    if prefix is not None:
        relation = ("prefix", bytes(prefix))
    if fold is not None:
        relation = ("fold", bytes(fold))
    return frozen(policy), relation, frozen(interface)


def declare(relations, text):
    if text is None or not relations:
        return text
    rules = [bytes(rule).replace(b"\n", b" ").strip() for rule in relations]
    return b" ".join([*rules, bytes(text)])


def measure(start):
    return round((time.perf_counter() - start) * 1000, 3)


def identity(*fields):
    return digest(json.dumps(fields, separators=(",", ":")).encode())


HUGE_PAGES = "glibc.malloc.hugetlb=1:glibc.malloc.top_pad=67108864"


@functools.cache
def huge_pages(path="/sys/kernel/mm/transparent_hugepage/enabled"):
    try:
        return "[never]" not in Path(path).read_text()
    except OSError:
        return False


def environment(folder):
    kept = switches.environment(folder)
    if huge_pages():
        kept.setdefault("GLIBC_TUNABLES", HUGE_PAGES)
    return kept


def child(folder):
    return environment(folder) | {"PEL_PARENT": str(os.getpid())}


def shared_cache():
    chosen = os.environ.get("PEL_CACHE")
    if chosen == "0":
        return None
    if chosen:
        return Path(chosen).absolute()
    base = os.environ.get("XDG_CACHE_HOME")
    return (Path(base) if base else Path.home() / ".cache") / "pel"


def tool_hashes(compiler, binaries, theories=ROOT / "prover/theories"):
    tools = [compiler, *(binaries / n for n in ("pel-prover", "pel-receive"))]
    texts = [Path(__file__), *(HERE / "proof").rglob("*.thy"), *Path(theories).rglob("*.thy")]
    return tuple(stamp(p) for p in tools) + tuple(digest(p.read_bytes()) for p in sorted(texts))


def settings(binaries, env):
    known = switches.names(binaries)
    return tuple(sorted(row for row in env.items() if row[0] in known))


def toolchain(hashes, binaries, env):
    chosen = [row for row in settings(binaries, env) if row[0] != "PEL_FIND"]
    return identity(chosen, *hashes)


def image_directory(cache, source, without):
    return cache / "images" / identity(digest(source), without)


def decision(cache, source, tools, without=""):
    folder = image_directory(cache, source, without)
    return folder / f"{identity(folder.name, tools)}.json"


def decided(cache, source, tools, without=""):
    if cache is None:
        return None
    try:
        found = json.loads(decision(cache, source, tools, without).read_text())
        if not isinstance(found, dict) or set(found) != {"image", "plain"}:
            return None
        if found["plain"] not in ("", "vectors", "haste"):
            return None
        return found if re.fullmatch("[0-9a-f]{64}", found["image"]) else None
    except (OSError, ValueError, TypeError):
        return None


def decide(cache, source, tools, image, plain, without=""):
    if cache is None:
        return
    place = decision(cache, source, tools, without)
    with contextlib.suppress(OSError):
        place.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile("w", dir=place.parent, delete=False) as f:
            json.dump({"image": image, "plain": plain}, f)
        os.replace(f.name, place)


def left_out(without, plain):
    names = sorted({*without.split(","), *plain.split(",")} - {""})
    return ("--without", ",".join(names)) if names else ()


def previous_image(tool, chosen, env, without):
    cache = shared_cache()
    if cache is None:
        return None
    source = Path(chosen).read_bytes()
    try:
        if not image_directory(cache, source, without).is_dir():
            return None
    except OSError:
        return None
    tools = toolchain(tool_hashes(tool, tool.parent), tool.parent, env)
    return decided(cache, source, tools, without)


def compiled(tool, chosen, folder, without="", system=None):
    env = os.environ.copy()
    found = previous_image(tool, chosen, env, without)
    first = left_out(without, found["plain"] if found else "")
    command = [tool, *first, "compile", chosen, folder]
    if system is not None:
        command.extend(("--system", system))
    subprocess.run(command, check=True, capture_output=True, env=env)
    image = digest((Path(folder) / "body.bin").read_bytes())
    if found is None:
        return f"image {image}, no check of it is known here"
    if found["image"] != image:
        return f"image {image}, not the image that was checked ({found['image']})"
    return f"image {image}, the one that 'pel check' accepted here"


def artifact(path, limit):
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        with os.fdopen(fd, "rb") as stream:
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size < limit:
                raise Rejected(f"invalid file or size for {path.name}")
            data = stream.read(info.st_size)
            if len(data) != info.st_size or stream.read(1):
                raise Rejected(f"size changed while reading {path.name}")
            return data
    except OSError as e:
        raise Rejected(f"cannot read {path.name}: {e.strerror}") from e


def invoke(*args, home=None, early=None, env=None):
    home = home or Path(args[0]).parent
    kept = (env or child(home)) | ({"PEL_EARLY": "1"} if early else {})
    pipes = {"stdout": subprocess.PIPE, "stderr": subprocess.PIPE}
    with tempfile.TemporaryFile() as out, subprocess.Popen(
        args, env=kept, stdin=subprocess.DEVNULL, **pipes | {"stdout": out}
    ) as p:
        try:
            said = b""
            for line in p.stderr:
                if early and line.startswith(b"\x1d"):
                    early(*line[1:].decode(errors="replace").rstrip("\n").split("\t", 2))
                else:
                    said += line
            p.wait()
        except BaseException:
            p.kill()
            raise
        out.seek(0)
        told = out.read()
    if p.returncode:
        opened = p.returncode == 3 and len(args) > 1 and args[1] == "--report-open"
        raise (OpenCondition if opened else Rejected)(
            (said or told).decode(errors="replace").rstrip()
            or f"{args[0]} stopped with {p.returncode}"
        )
    return told


def model_id(nodes):
    keys = []
    for i, obj in enumerate(nodes):
        data = (
            b"pel-arm64-reference-1"
            + bytes([i])
            + b"".join(keys)
            + bytes.fromhex(obj["SHA256"])
        )
        keys.append(hashlib.sha256(data).digest())
    return keys[-1].hex()


def word(n):
    return struct.pack(">I", n)


FULL = 86
KEPT = 1 << 27
MEMORY = "PEL_MEMORY_GB sets another limit"


def allowed():
    if asked := os.environ.get("PEL_MEMORY_GB"):
        return asked
    size = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") / 2**30
    return f"{size / 4:.3f}".rstrip("0").rstrip(".")


class Worker:
    def __init__(self, *args, env=None, stderr=None):
        self.env = env
        self.stderr = stderr
        self.program = Path(args[0])
        self.args = args
        self.start()

    def start(self):
        env = self.env or child(self.program.parent)
        self.settings = {k: v for k, v in env.items() if k.startswith("PEL_")}
        self.process = subprocess.Popen(
            self.args,
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=self.stderr,
        )
        self.stopped = self.used = False
        self.last = None

    def stop(self):
        self.stopped = True
        self.process.kill()

    def close(self):
        if self.stopped:
            self.process.wait()
            with contextlib.suppress(BrokenPipeError):
                self.process.stdin.close()
            self.process.stdout.close()
            return
        self.process.stdin.close()
        try:
            code = self.process.wait(timeout=15)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
            raise
        finally:
            self.process.stdout.close()
        if code not in (0, -signal.SIGINT):
            raise RuntimeError(f"worker exited with {code}")

    def read(self, length):
        data = self.process.stdout.read(length)
        if len(data) != length:
            raise RuntimeError("truncated worker response")
        return data

    def count(self):
        return struct.unpack(">I", self.read(4))[0]

    def prove(self, args):
        fields = [str(a).encode() for a in [len(args), *args]]
        payload = word(len(fields)) + b"".join(word(len(f)) + f for f in fields)
        try:
            self.process.stdin.write(payload)
            self.process.stdin.flush()
            if self.count() != 3:
                raise RuntimeError("invalid prover response")
            status, out, error = [self.read(self.count()).decode() for _ in range(3)]
        except (RuntimeError, BrokenPipeError):
            if self.stopped or self.process.wait() != FULL:
                raise
            used = self.used
            self.process.stdin.close()
            self.process.stdout.close()
            self.start()
            if used:
                return self.prove(args)
            raise Unplaced(f"this needs more than {allowed()} GB of memory; {MEMORY}") from None
        self.used = True
        if status != "ok":
            raise Unplaced(error or out)
        return out

    def request(self, request, prefix=b""):
        self.process.stdin.write(prefix + json.dumps(request).encode() + b"\n")
        self.process.stdin.flush()
        return json.loads(self.process.stdout.readline())

    def prepare(self, proofs):
        start = time.perf_counter()
        files = [p.object() for p in proofs]
        reply = self.request(files, b"prepare ")
        if reply["OK"] or not reply.get("Prepared"):
            raise Refused(reply.get("Error", "invalid preparation reply"))
        if reply["Files"] != len(files) or reply["Model"] != model_id(files[:5]):
            raise RuntimeError("mismatched preparation")
        return reply, measure(start)

    def receive(self, request):
        reply = self.request(request)
        if not reply["OK"]:
            raise Refused(reply["Error"])
        layers = request.get("Layers", ())
        pieces = [piece["SHA256"] for piece in request.get("Pieces", ())]
        count = 10 + len(pieces) + 2 * ("Policy" in request) + 3 * len(layers)
        if reply["Model"] != model_id(request["Model"]) or reply["Files"] != count:
            raise RuntimeError("mismatched model or proof count")
        if reply.get("Pieces", []) != pieces:
            raise RuntimeError("mismatched receipt for the proof pieces")
        for row, actual in zip(layers, reply.get("Layers", ()), strict=True):
            if any(actual.get(k) != v["SHA256"] for k, v in row.items()):
                raise RuntimeError("mismatched component receipt")
        for key in (*ROLES, "Image"):
            if reply.get(key) != request.get(key, {}).get("SHA256"):
                raise RuntimeError("mismatched receipt for " + key)
        link = request.get("Linked", {})
        if reply.get("Linked") != link.get("SHA256") or reply.get("Symbol") != link.get(
            "Symbol"
        ):
            raise RuntimeError("mismatched receipt for linked function")
        return reply


@dataclass(frozen=True)
class Proof:
    path: Path
    sha: str
    key: str
    pieces: tuple = ()
    piece: bool = False

    @property
    def library(self):
        return self.path.with_suffix(".lib")

    def object(self):
        found = {"Path": str(self.path), "SHA256": self.sha}
        return {**found, "Piece": True} if self.piece else found


def expand(proofs):
    return [item for p in proofs for item in (*p.pieces, p)]


class Single:
    def __init__(self, *command):
        self.command = command

    def prove(self, args):
        try:
            return invoke(*self.command, *args).decode()
        except Rejected as e:
            raise Unplaced(str(e)) from e


class Prover:
    def __init__(self, worker, store, units=None, limit=48):
        self.worker = worker
        self.store = store
        self.units = units
        self.limit = limit
        self.lock = threading.Lock()
        self.cache = OrderedDict()
        self.restart()

    def restart(self):
        self.again = False
        self.reused = self.asked = 0

    def renew(self):
        while self.cache:
            _, old = self.cache.popitem()
            shutil.rmtree(old.path.parent)
        self.restart()
        self.again = True

    def build(self, name, dependencies, inputs, *export, pieces=(), piece=False, compact=None):
        hashes = [digest(data) for data in inputs]
        export = [name for name in export if name]
        dependencies = expand(dependencies) + list(pieces)
        key = identity(name, [p.key for p in dependencies], hashes, export)
        if compact is None:
            compact = name == "candidate" or piece and export
        else:
            key = identity("compact" if compact else "library", key)
        with self.lock:
            if key in self.cache:
                self.cache.move_to_end(key)
                self.cache[key] = replace(self.cache[key], pieces=tuple(pieces))
                return self.cache[key], True
        folder = Path(tempfile.mkdtemp(dir=self.store, prefix=name + "-"))
        try:
            lib = folder / (name + ".lib")
            trace = folder / (name + ".holproof")
            args = [arg for dep in dependencies for arg in ("--use", dep.library)]
            for i, data in enumerate(inputs):
                source = folder / f"{name}{i}.thy"
                source.write_bytes(data)
                args.append(source)
            if compact:
                args.append("--compact")
            if self.units is not None:
                args.extend(("--units", self.units))
                if self.again:
                    args.append("--again")
            args.extend(("--save", lib, "--export", trace, *export))
            report = self.worker.prove(args)
            for source in folder.glob("*.thy"):
                source.unlink()
            if found := re.search(r"^units: (\d+) of (\d+)$", report, re.MULTILINE):
                with self.lock:
                    self.reused += int(found[1])
                    self.asked += int(found[2])
            p = Proof(trace, stamp(trace), key, tuple(pieces), piece)
        except BaseException as e:
            shutil.rmtree(folder)
            if isinstance(e, Unplaced):
                e.scripts = {f"{name}{i}.thy": data for i, data in enumerate(inputs)}
            raise
        with self.lock:
            self.cache[key] = p
            if len(self.cache) > self.limit:
                self.drop()
        return p, False

    def drop(self):
        _, old = self.cache.popitem(last=False)
        shutil.rmtree(old.path.parent)

    def shrink(self, most):
        with self.lock:
            sizes = [sum(f.stat().st_size for f in p.path.parent.iterdir()) for p in self.cache.values()]
            total = sum(sizes)
            for size in sizes:
                if total <= most:
                    break
                self.drop()
                total -= size


@contextlib.contextmanager
def model_lock(shelf, mode):
    fd = os.open(shelf, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(fd, mode)
        yield
    finally:
        os.close(fd)


def expected_model(names):
    try:
        pins = json.loads((HERE / "proof/model.json").read_bytes())
    except (OSError, ValueError):
        return None
    expected = {}
    keys = []
    for name, texts in names:
        key = identity(name, keys, texts, [])
        row = pins.get(name) if isinstance(pins, dict) else None
        if not isinstance(row, dict) or row.get("key") != key:
            return None
        if any(not isinstance(row.get(s), str) for s in (".lib", ".holproof")):
            return None
        expected[name] = row
        keys.append(key)
    return expected


def basis(prover, theories, model=MODEL, *, read=Path.read_bytes):
    inputs = dict(theory_files(theories, model, read=read))
    program = prover.worker.program
    names = [[name, [digest(text) for text in texts]] for name, texts in inputs.items()]
    root = shared_cache() if (ROOT / "MANIFEST.json").is_file() else program.parent
    fresh = os.environ.get("PEL_MODEL") == "0"
    previous = None
    if root is not None:
        shelf = root / "model"
        place = shelf / identity("model", stamp(program), names)
        expected = expected_model(names) if not fresh else None
        if expected:
            with contextlib.suppress(OSError, ValueError, KeyError, TypeError):
                with model_lock(shelf, fcntl.LOCK_SH):
                    previous = place.stat()
                    return borrow(prover, place, expected)
    proofs = []
    for name, texts in inputs.items():
        node, _ = prover.build(name, proofs, texts)
        proofs.append(node)
    if root is None:
        return proofs
    if fresh:
        if shelf.is_dir():
            with model_lock(shelf, fcntl.LOCK_SH):
                compare(place, proofs)
        return proofs
    with contextlib.suppress(OSError):
        keep(shelf, place, proofs, previous)
    return proofs


def compare(place, proofs):
    if not place.exists():
        return
    for p in proofs:
        made = {".lib": stamp(p.library), ".holproof": p.sha, "key": p.key}
        try:
            row = json.loads((place / "index.json").read_text())[p.path.stem]
            files = [stamp(place / (p.path.stem + s)) for s in (".lib", ".holproof")]
        except (OSError, ValueError, KeyError, TypeError) as e:
            raise RuntimeError(f"cannot read the stored model in {place}: {e}") from e
        if row != made or files != [made[".lib"], made[".holproof"]]:
            raise RuntimeError(
                f"the stored model in {place} does not follow from the theory files: "
                f"{p.path.stem} differs"
            )


def borrow(prover, place, expected):
    if json.loads((place / "index.json").read_bytes()) != expected:
        raise ValueError("the stored model differs from the selected theories")
    folder = Path(tempfile.mkdtemp(dir=prover.store, prefix="model-"))
    proofs = []
    for name, row in expected.items():
        for suffix in (".lib", ".holproof"):
            file = folder / (name + suffix)
            shutil.copyfile(place / file.name, file)
            if stamp(file) != row[suffix]:
                raise ValueError(f"{file.name} changed")
        trace = folder / (name + ".holproof")
        proofs.append(Proof(trace, row[".holproof"], row["key"]))
    with contextlib.suppress(OSError):
        os.utime(place)
    return proofs


def keep(shelf, place, proofs, previous):
    if previous is None and place.exists():
        return
    shelf.mkdir(mode=0o700, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=shelf) as name:
        staging = Path(name)
        folder = staging / "model"
        folder.mkdir()
        rows = {}
        for p in proofs:
            for file in (p.library, p.path):
                shutil.copyfile(file, folder / file.name)
            sums = {".lib": stamp(p.library), ".holproof": p.sha}
            rows[p.path.stem] = {**sums, "key": p.key}
        (folder / "index.json").write_text(json.dumps(rows))
        with model_lock(shelf, fcntl.LOCK_EX), contextlib.ExitStack() as undo:
            if place.exists():
                current = place.lstat()
                if (
                    previous is None
                    or not stat.S_ISDIR(current.st_mode)
                    or not os.path.samestat(previous, current)
                ):
                    return
                damaged = place.rename(staging / "damaged")
                undo.callback(damaged.rename, place)
            folder.rename(place)
            undo.pop_all()
            old = [
                path
                for path in shelf.iterdir()
                if path != place
                and re.fullmatch("[0-9a-f]{64}", path.name)
                and stat.S_ISDIR(path.lstat().st_mode)
            ]
            old.sort(key=lambda path: path.stat().st_mtime_ns)
            for path in old[:-3]:
                path.rename(staging / path.name)


def crew_files(*, read=Path.read_bytes):
    folder = HERE / "proof/threads"
    names = read(folder / "order.txt").decode().split()
    names = [x for x in names[: names.index(CREW) + 1] if x != "grants"]
    return [read(folder / f"{name}.thy") for name in names]


def execution_files(text, *, read=Path.read_bytes):
    if b" = conforms_crew " in text:
        return crew_files(read=read)
    if not re.search(rb" covered(_at p)? 1", text):
        return []
    folder = HERE / "proof/calm"
    paths = [folder / "runs.thy"]
    if re.search(rb"^define (lowered|ghosts_typed) ", text, re.M):
        paths.append(folder / "front.thy")
    return [read(path) for path in paths]


def theory_paths(theories, model):
    for name in model:
        folder = HERE / "proof" if name == "bridge" else theories
        parts = BASE if name == "base" else (name,)
        if name == "bridge":
            parts = (
                "execution",
                *parts,
                "modules",
                "tables",
                "pages",
                "signals",
                "blocks",
                "reads",
                "writes",
                "stores",
                "calls",
                "equal",
                "compare",
                "frames",
                "search",
                "lanes",
                "masks",
                "bytes",
                "effects",
                "threads/grants",
                "calm/start",
                "calm/page",
            )
        inputs = [folder / (part + ".thy") for part in parts]
        if name == "machine":
            inputs.append(HERE / "proof/target.thy")
        yield name, inputs


def theory_files(theories, model, *, read=Path.read_bytes):
    for name, paths in theory_paths(theories, model):
        yield name, [read(path) for path in paths]


DOUBTS = 4


def explain(error, origins, reasons="", given=False):
    return filled(explained(error, origins, reasons, given), error)


def filled(found, error):
    ended = rf"(?:this|the search) needs more than \S+ GB of memory(?: here and was stopped)?; {MEMORY}"
    full = re.search(ended, str(error)) or re.search(ended, str(found))
    head = re.match(r"line \d+: (cannot prove [^\n]*)?", str(found))
    if not full or not head:
        return found
    return Rejected(head[0] + ("\n  " if head[1] else "") + full[0], str(error))


def unsolved(number, message):
    return re.search(rf": checked_{number}: (?:line \d+: )?(?:unsolved goal|close: close: false when )", message)


def explained(error, origins, reasons, given):
    message = str(error)
    if not isinstance(error, Unplaced):
        return error
    whole = (
        ("source_transition:", "cannot prove the fold transition"),
        (
            r"\b(?:layer\d+_)?(?:direct|source_combined):",
            "cannot prove the declared result",
        ),
    )
    for mark, text in whole:
        if re.search(mark, message):
            return Rejected(opened(reasons) + text, message)
    match = re.search(
        r"\b(?:layer\d+_)?(?:checked|established|interval|extract)_(\d+):", message
    )
    if match:
        chosen = stuck(match[1], origins, reasons)
        for row in origins.splitlines():
            number, line, reason, predicate = row.split("\t")
            if number == chosen:
                told = [
                    row.split("\x1f")[1:]
                    for row in reasons.split("\n")
                    if row.startswith(number + "\x1f")
                ]
                goal, *notes = told[0] if told else predicate.split("\x1f")
                notes = [note for note in notes if note != "open"]
                reason = "assertion" if reason == "Step" else reason.lower()
                info = f"line {line}: cannot prove {reason} ({goal})"
                known = [f"  {note}" for note in notes if not note.startswith("hint: ")]
                hints = [f"  {note}" for note in notes if note.startswith("hint: ")]
                known = ["  known:", *(f"  {note}" for note in known)] if known else []
                hints += parting(line, goal, reasons)
                more = others(number, origins, reasons)
                kind = OpenCondition if unsolved(match[1], message) else Rejected
                return kind("\n".join([info, *known, *hints, *more]), message)
    if not given and (text := stopped(message, origins, reasons, error.scripts)):
        return Rejected(text, message)
    text = placed(message, reasons, given)
    if given and re.match(
        r"\S*/candidate\d+\.thy: line \d+: go\d+: line \d+: "
        r"(?:arith: arith cannot prove this(?:\n|$)|close: close: false when )",
        message,
    ):
        return OpenCondition(text, message)
    return Rejected(text, message)


def stopped(message, origins, reasons, scripts):
    found = re.match(r"\S*/([^/\s]+\.thy): line \d+: (\w+): line (\d+): ", message)
    if not found or re.search(FAULT, message.split("\n")[0]):
        return None
    file, lemma, line = found.groups()
    steps = scripts.get(file, b"").decode().split("\n")[: int(line)]
    rows = [row.split("\t") for row in origins.splitlines()]
    rows = {row[0]: row[1:] for row in rows}
    told = [row.split("\x1f") for row in reasons.split("\n")]
    told = {row[0]: row[1] for row in told if len(row) > 1}
    for step in reversed(steps):
        if step.startswith("theorem "):
            return None
        name = re.match(r"  have (?:(raw|stated|real)|need)(\d+) ", step)
        if name and name[1] and f"{lemma}.{name[2]}" in rows:
            line, _, text = rows[f"{lemma}.{name[2]}"]
            promise, needs = text.split("\x1f")
            first = f"line {line}: the called function promises `{promise}`, but the proof cannot use it after this call"
            if needs:
                return f"{first}\n  it needs `{needs}` too: state that in the contract of the called function"
            return f"{first}\n  {AWAY}"
        if name and not name[1] and name[2] in told:
            line, reason, _ = rows[name[2]]
            return f"line {line}: `{told[name[2]]}` is shown ({reason.lower()}), but the proof cannot use it here\n  {AWAY}"
    return None


def stuck(number, origins, reasons):
    left = {
        row.split("\x1f")[0] for row in reasons.split("\n") if row.endswith("\x1fopen")
    }
    rows = [row.split("\t") for row in origins.splitlines()]
    keys = [row[0] for row in rows]
    at = keys.index(number) if number in keys else len(rows)
    for key, _, reason, _ in rows[at + 1 :]:
        if reason != "Step":
            break
        if key in left:
            return key
    return number


def parting(line, goal, reasons):
    rows = [row.split("\x1f") for row in reasons.split("\n")]
    rows = {row[0]: row[1] for row in rows if len(row) == 4}

    def split(text):
        line, _, file = text.partition(" ")
        return line, file

    here, file = split(line)
    found = []
    for key in (key for key in rows if key.startswith("exit")):
        (start, own), (end, _) = split(rows[key]), split(rows["end" + key[4:]])
        begin = max(
            (
                int(split(rows[f])[0])
                for f in rows
                if re.fullmatch(r"fn\d+", f)
                and split(rows[f])[1] == file
                and int(split(rows[f])[0]) <= int(here)
            ),
            default=0,
        )
        if own == file and begin <= int(start) <= int(end) < int(here):
            found.append(int(start))
    if not found or not re.search(r"forall|\w\(", goal):
        return []
    return [
        f"  hint: the `break` in line {max(found)} leads here too, and a `forall` shown before it is not known after the loop; `assert` it again here"
    ]


def others(number, origins, reasons):
    rows = [row.split("\x1f") for row in reasons.split("\n")]
    left = {row[0]: row[1] for row in rows if row[-1] == "open" and row[0] != number}
    found = []
    for row in origins.splitlines():
        key, line, reason, _ = row.split("\t")
        reason = "assertion" if reason == "Step" else reason.lower()
        text = f"line {line}: {reason} ({left.get(key, '')})"
        if key in left and text not in found:
            found.append(text)
    if not found:
        return []
    rest = [f"    and {len(found) - 8} more"] if len(found) > 8 else []
    return [
        "  no proof found either for:",
        *(f"    {text}" for text in found[:8]),
        *rest,
    ]


def opened(reasons):
    row = re.search(r"^fn\x1f([^\x1f]+)\x1f", reasons, re.M)
    return f"line {row[1]}: " if row else ""


def broken(error, told):
    inner = re.match(r"/[^\n]*\.holproof: line \d+: ", str(error))
    return Rejected(told, str(error)) if inner else error


def filter_issue(error, page):
    if str(error) != f"{INTERNAL}: the proof failed" or not isinstance(error.__cause__, Unplaced):
        return None
    head, _, context = error.inner.partition("\n")
    step = re.fullmatch(
        r".*/candidate\d+\.thy: line \d+: (stable_rank|stable_result|pack_bound): line \d+: "
        r"(?:assumption: no assumption matches|ifs: ifs: no condition decided|"
        r"unfold: nothing to simplify|arith: arith cannot prove this)",
        head,
    )
    facts, _, needed = context.partition("|- ")
    if not step or not needed:
        return None
    if step[1] == "pack_bound":
        at = re.match(r"f (?:s|\(s \+ (\d+)\)) = ", needed)
        if at:
            return (
                f"cannot match the instruction at byte offset {at[1] or 0} in this function to the expected byte filter"
                "\n  Check that the selected object matches the declaration."
            )
        return None
    if step[1] == "stable_rank":
        specs = [d for d in page.row["definitions"] if d["kind"] == "spec"]
        if len(specs) == 1:
            spec, = specs
            return (
                f"line {spec['line']}: cannot prove that '{spec['name']}' matches the filter's prefix count"
                "\n  Check that the count starts at zero and increases by one exactly when the filter keeps a byte."
            )
        return None
    count = re.search(r"^ +\w+: (\w+) = spec_\w+ ", facts, re.M)
    if not count:
        return None
    reason = "cannot prove a postcondition for the byte filter"
    bounds = re.search(r"^ +\w+: (\w+) <= (\w+)\n +\w+: \2 < ", facts, re.M)
    if bounds and bounds[1] == "0":
        pattern = r"forall\s+\w+\s+in\s+0\s*\.\."
        hint = "Check the output position and value of each retained byte."
    elif bounds and bounds[1] == count[1]:
        pattern = r"forall\s+\w+\s+in\s+result\s*\.\."
        hint = "Check that the suffix starting at result keeps its original bytes."
    elif not bounds:
        pattern = r"(?!forall\b)"
        hint = ""
    else:
        return reason
    clauses = [clause for clause in page.ensures if re.match(pattern, clause)]
    if len(clauses) == 1:
        clause, = clauses
        if re.match(r"result\s*==", clause):
            hint = "Check that the return value is the number of bytes retained."
        source = page.source[0]
        if source.count(clause) == 1:
            line = source.count("\n", 0, source.index(clause)) + 1
            reason = f"line {line}: cannot prove postcondition ({clause})"
    return f"{reason}\n  {hint}" if hint else reason


def placed(message, reasons, given=False):
    rows = [row.split("\x1f") for row in reasons.split("\n")]
    rows = {row[0]: row[1:] for row in rows if len(row) == 4}
    if "fn" not in rows:
        return f"{INTERNAL}: the proof failed"
    if given:
        raw = f"\n  it does not reduce its narrow arguments first: the bits above {rows['raw'][1]} can hold anything" if "raw" in rows else ""
        return opened(reasons) + OTHER + raw
    match = re.search(r": line \d+: (\w+):", message)
    name = match[1] if match else ""
    broken = not match or re.search(FAULT, message.split("\n")[0])
    for kind, told in ("spec_", "specification"), ("lemma_", "lemma"):
        found = [key for key in rows if key.startswith(kind) and name.startswith(key)]
        if found:
            line, own, _ = rows[max(found, key=len)]
            return f"line {line}: {INTERNAL}: the proof about the {told} '{own}' failed"
    number = re.fullmatch(r"[a-z_]+?((\d+)(?:_\d+)?)(?:_\w+)?", name)
    keys = (name, f"go{number[1]}", f"fn{number[2]}") if number else ()
    key = next((key for key in keys if key in rows), "fn")
    line, function, text = rows[key]
    where = f" at {text}" if key.startswith("go") else ""
    failed = f"the proof of the machine code of '{function}' failed{where}"
    if broken:
        return f"line {line}: {INTERNAL}: {failed}"
    doubt = "either a condition does not hold here, or the prover has a gap"
    return f"line {line}: {failed}; {doubt}"


def first_condition(error):
    line = str(error).partition("\n")[0]
    if re.match(r"line \d+(?: of [\w.-]+\.pel)?: cannot prove ", line):
        return line
    return ""


def weakened(frames, name):
    spec, kind = name.removeprefix("spec_").rsplit("_", 1)
    old = kind == "same" and frames.count(name) == 1
    form = "takes its old form" if old else "is left out"
    return f"the frame theorem '{kind}' of '{spec}' was refused and {form}"


def dependencies(proofs):
    count = len(proofs)
    if count == 8:
        return proofs[:6]
    if count == 10 or (count >= 12 and count % 3 == 0):
        return proofs[:5]
    if count >= 12 and count % 3 == 1:
        return [*proofs[:5], proofs[10 if count == 13 else count - 4], proofs[-1]]
    return proofs


def chain(interface, callers):
    if len(callers) > 8 or (callers and interface is None):
        raise Rejected("up to eight callers require a local callee declaration")
    return tuple(bytes(item) for item in callers)


def check_again(checker, proofs, image, sha, worker=None, process=None):
    proofs = expand(proofs)
    pieces = sum(p.piece for p in proofs)
    args = [
        str(image),
        sha,
        *(("--process", process["Path"], process["SHA256"], process["Symbol"]) if process else ()),
        *(("--pieces", str(pieces)) if pieces else ()),
        *(arg for p in proofs for arg in (str(p.path), p.sha)),
    ]
    if worker is not None:
        try:
            reply = worker.request(args)
        except KeyboardInterrupt:
            worker.stop()
            raise
        if "Error" in reply:
            raise Rejected(reply["Error"])
        if reply.get("Checked") != args or reply.get("ModelHits") not in (0, len(MODEL)):
            raise Rejected("mismatched Python replay")
        return reply["ModelHits"]
    return invoke(
        sys.executable,
        "-IB",
        HERE / "check/replay.py",
        checker,
        *args,
        home=ROOT / "target/release",
    ).decode()


class Disagreement(RuntimeError):
    pass


class Undecided(RuntimeError):
    pass


def build_native(binary):
    name = "holrecords"
    program = HERE / f"examples/{name}.pel"
    tool = binary / "pel-core"
    system = "macos" if sys.platform == "darwin" else "linux"
    used = used_files(program, system)
    texts = {p: p.read_bytes() for p in (program, *used, HERE / "program.py", tool)}
    key = digest(b"".join(map(bytes.fromhex, map(digest, texts.values()))))
    out = (binary / f"{name}-{key[:16]}").resolve()
    if not out.exists():
        with tempfile.TemporaryDirectory(dir=binary) as folder:
            fresh = Path(folder) / name
            for path in (program, *used):
                (Path(folder) / path.name).write_bytes(texts[path])
            rooms = (f"--room={room}={size}" for room, size in CHECKER_ROOMS.items())
            invoke(
                sys.executable,
                "-IB",
                HERE / "program.py",
                Path(folder) / program.name,
                name,
                "--system",
                system,
                "--out",
                fresh,
                *rooms,
                home=binary,
            )
            fresh.replace(out)
    return out


@functools.cache
def local_checker_directory():
    folder = tempfile.TemporaryDirectory(prefix="pel-checker-")
    atexit.register(folder.cleanup)
    return Path(folder.name)


def proved_native(binary):
    home = HERE / "examples/checker/proved" / SYSTEM
    used = (*sorted(home.iterdir()), HERE / "proved.py", HERE / "program.py")
    key = digest("".join(digest(p.read_bytes()) for p in used).encode())
    dest = local_checker_directory() if (ROOT / "MANIFEST.json").is_file() else binary
    out = (dest / f"proved-{key[:16]}").resolve()
    if not out.exists():
        with tempfile.TemporaryDirectory(dir=dest) as folder:
            fresh = Path(folder) / "holrecords"
            invoke(sys.executable, "-IB", HERE / "proved.py", "link", fresh, home=binary)
            fresh.replace(out)
    return out


def choose_native(args):
    if getattr(args, "claim", None) and not args.records:
        raise SystemExit("--claim needs --records")
    return proved_native(args.bin) if args.records else None


def check_native(checker, proofs, image, sha, claim=None):
    proofs = expand(proofs)
    pieces = sum(p.piece for p in proofs)
    command = [sys.executable, "-IB", HERE / "check/native.py"]
    command += [checker] if claim is None else ["--claim", checker]
    command += [HERE / "examples/checker/logic.trace", image, sha]
    command += ["--pieces", str(pieces)] if pieces else []
    command += [arg for p in proofs for arg in (p.path, p.sha)]
    run = subprocess.run(command, env=environment(ROOT / "target/release"), capture_output=True)
    why = run.stderr.decode(errors="replace").strip()
    if run.returncode == 1 and why.startswith("rejected: "):
        raise Rejected(why)
    if run.returncode:
        raise Undecided(why or f"native.py stopped with {run.returncode}")
    if claim is not None:
        Path(claim).write_bytes(run.stdout)


CHECKER_ROOMS = {"m": 6425678848, "text": 1 << 26, "told": 23072768}
OUTPUT = object()
LEAF, CALLER = "16", "18"


class CompilerRequests:
    def __init__(self, binary):
        self.binary = binary
        self.lock = threading.Lock()
        self.worker = None
        self.closed = False

    def start(self, env):
        self.directory = os.getcwd()
        self.errors = tempfile.TemporaryFile()
        try:
            self.worker = Worker(self.binary, "revisions", env=env.copy(), stderr=self.errors)
        except BaseException:
            self.errors.close()
            raise

    def close(self):
        with self.lock:
            self.closed = True
            self.retire()

    def retire(self):
        if self.worker:
            worker, self.worker = self.worker, None
            try:
                worker.close()
            finally:
                self.errors.close()

    def run(self, command, env):
        args = tuple(map(os.fsencode, (self.binary, *command)))
        frame = b"\0".join(args)
        if len(frame) > 128 * 1024 or any(b"\0" in arg for arg in args):
            return invoke(self.binary, *command, env=env)
        with self.lock:
            if self.closed:
                return invoke(self.binary, *command, env=env)
            if self.worker and (env != self.worker.env or self.directory != os.getcwd()):
                self.retire()
            if not self.worker:
                self.start(env)
            worker = self.worker
            try:
                worker.process.stdin.write(word(len(frame)) + frame)
                worker.process.stdin.flush()
                done, status = worker.read(2)
                if done > 1 or status > 3:
                    raise RuntimeError("invalid compiler response")
                reply = worker.read(worker.count())
            except BaseException as e:
                worker.stop()
                self.errors.seek(0)
                message = self.errors.read().decode(errors="replace").rstrip()
                self.retire()
                if isinstance(e, (OSError, RuntimeError)):
                    raise Rejected(message or str(e)) from None
                raise
            if done:
                self.retire()
                with contextlib.suppress(OSError):
                    self.start(env)
        if status == 2:
            return invoke(self.binary, *command, env=env)
        if status:
            raise Rejected(reply.decode(errors="replace").rstrip() or f"{self.binary} stopped with {status}")
        return reply


class InstalledCompiler:
    def __init__(self, binary, store):
        self.store = store
        self.binary = Path(binary).resolve()
        self.home = self.binary.parent
        self.early = None
        self.requests = None

    def render(self, outputs, *args):
        return self.produce(outputs, args, child(self.home))

    def produce(self, outputs, args, env):
        with tempfile.TemporaryDirectory(dir=self.store) as name:
            folder = Path(name)
            command = []
            for i, arg in enumerate(args):
                if isinstance(arg, bytes):
                    path = folder / f"input{i}"
                    path.write_bytes(arg)
                    command.append(path)
                else:
                    command.append(folder if arg is OUTPUT else arg)
            if self.requests and not self.early:
                reply = self.requests.run(command, env)
            else:
                reply = invoke(self.binary, *command, env=env, early=self.early)
            if outputs is None:
                return reply
            return tuple((folder / path).read_bytes() for path in outputs)


class Compiler(InstalledCompiler):
    def __init__(self, binary, store, budget=32 << 20, *, revisions=False):
        super().__init__(binary, store)
        self.binary = store / "pel-core"
        shutil.copyfile(binary, self.binary)
        self.binary.chmod(0o500)
        if revisions:
            self.requests = CompilerRequests(self.binary)
        self.budget = budget
        self.used = 0
        self.entries = OrderedDict()
        self.lock = threading.Lock()
        self.calls = self.hits = 0
        self.env = None
        self.relations = {
            mode: (
                (HERE / f"proof/{mode}.thy").read_bytes(),
                (HERE / f"proof/{theory}.thy").read_bytes(),
            )
            for mode, theory in (("prefix", "partition"), ("fold", "reduction"))
        }

    def read_contract(self, action, text, *rest, used=()):
        import contract

        if not self.requests:
            return contract.ask(action, text, *rest, used=used)
        args = (action, text.encode(), *rest, *(part.encode() for part in used))
        try:
            return json.loads(self.produce(None, args, self.env or child(self.home)))
        except Rejected as e:
            raise contract.Unsaid(str(e).strip()) from None

    def relation(self, selected, source=None):
        mode, rule = selected
        definitions, lemmas = self.relations[mode]
        files = ("policy.thy",) if source is None else ("policy.thy", "client.thy")
        args = () if source is None else (source,)
        policy, *proof = self.render(files, mode, rule, OUTPUT, *args)
        return definitions + b"\n" + policy, lemmas + b"\n" + proof[
            0
        ] if proof else None

    def render(self, outputs, *args):
        env = self.env or child(self.home)
        key = (outputs, args, settings(self.home, env))
        with self.lock:
            self.calls += 1
            if key in self.entries:
                self.hits += 1
                self.entries.move_to_end(key)
                return self.entries[key][1]
        result = self.produce(outputs, args, env)
        size = sum(len(b) for b in (*args, *result) if isinstance(b, bytes))
        with self.lock:
            if key not in self.entries and size <= self.budget:
                while self.used + size > self.budget or len(self.entries) >= 256:
                    _, (old, _) = self.entries.popitem(last=False)
                    self.used -= old
                self.entries[key] = size, result
                self.used += size
        return result

    def emit(self, folder, outputs, *args):
        for path, data in zip(outputs, self.render(outputs, *args), strict=True):
            (folder / path).write_bytes(data)


class Replay:
    def __init__(self, pool, worker):
        self.pool = pool
        self.worker = worker
        self.pending = []

    def start(self, proofs):
        prefix = tuple(expand(proofs))
        self.worker.last = self.pool.submit(self.worker.prepare, prefix)
        self.pending.append((prefix, self.worker.last))

    def follow(self, known, parts):
        from concurrent.futures import FIRST_COMPLETED, wait

        length = len(expand(known))
        for jobs in iter(parts.get, None):
            self.pending = [p for p in self.pending if len(p[0]) <= length]
            made, sent = [], 0
            for job in jobs:
                while not job.done():
                    busy = [j for j in (self.worker.last,) if j and not j.done()]
                    if not busy and len(made) > sent:
                        self.start([*known, *made])
                        sent = len(made)
                    else:
                        wait([job, *busy], return_when=FIRST_COMPLETED)
                if job.exception():
                    break
                made.append(job.result()[0])
            if len(made) > sent:
                self.start([*known, *made])

    def __enter__(self):
        return self

    def __exit__(self, kind, *rest):
        if kind is None or not issubclass(kind, Rejected) or issubclass(kind, Refused):
            for _, job in self.pending:
                job.exception()

    def finish(self, proofs, request):
        proofs = expand(proofs)
        fresh = set()
        early = 0
        steps = 0
        saved = {}
        for prefix, job in self.pending:
            if tuple(proofs[: len(prefix)]) != prefix:
                raise RuntimeError("proof prefix changed during replay")
            reply, elapsed = job.result()
            fresh.update(set(range(len(prefix))).difference(reply["Reused"] or ()))
            early += elapsed
            steps += reply["Replayed"]
            for metric in ("Obligations", "ReusedObligations", "ReusedSteps"):
                if metric in reply:
                    saved[metric] = saved.get(metric, 0) + reply[metric]
        start = time.perf_counter()
        if self.worker.last is not None:
            self.worker.last.exception()
        receipt = self.worker.receive(request)
        tail = measure(start)
        if fresh:
            reused = receipt["Reused"] or ()
            if not fresh.issubset(reused):
                raise RuntimeError("prepared proofs were evicted during replay")
            receipt["Reused"] = [i for i in reused if i not in fresh] or None
            receipt["Hits"] -= len(fresh)
            receipt["Replayed"] += steps
            for metric, amount in saved.items():
                receipt[metric] = receipt.get(metric, 0) + amount
        receipt.update(
            EarlyReplayMs=round(early, 3),
            FinalReplayMs=tail,
            ReplayMs=round(early + tail, 3),
        )
        return receipt


class Session(contextlib.ExitStack):
    local_statement = False
    process = False
    python_mode = "--serve"

    def __init__(
        self,
        binaries,
        theories,
        checker=None,
        native=None,
        claim=None,
        *,
        scalar=False,
        apart=False,
        cache=OUTPUT,
        frames=False,
        group=False,
        revisions=False,
        read_theory=Path.read_bytes,
    ):
        from concurrent.futures import ThreadPoolExecutor

        super().__init__()
        self.division = "split" if apart else "prove"
        self.asked = ("frames",) if frames else ()
        self.weakened = []
        self.plain = ""
        self.without = ""
        self.chosen = False
        self.heard = None
        self.receiver = None
        self.stored = [0, 0]
        self.cache = shared_cache() if cache is OUTPUT else cache
        try:
            self.bin = binaries.resolve()
            self.store = self.enter_context(workplace())
            self.checker = checker
            self.group = group
            self.python = None
            self.native = native
            self.claim = claim
            self.scalar = scalar
            self.pool = self.enter_context(ThreadPoolExecutor(max_workers=2))
            prover = ("pel-prover", "--worker", "--preload", str(len(MODEL)))
            left = self.worker(*prover)
            right = self.worker(*prover, *(("--resident",) if revisions else ()))
            self.receiver = self.worker("pel-receive", "--revisions" if revisions else "--serve")
            self.replay = self.enter_context(ThreadPoolExecutor(max_workers=1))
            self.read_theory = read_theory
            self.base = basis(Prover(left, self.store), theories, read=read_theory)
            self.replayers = {}
            if group and checker is not None:
                self.python = self.python_worker(self.python_mode)
            self.reference = Prover(left, self.store)
            self.demands = Prover(left, self.store)
            self.source = Prover(left, self.store)
            self.candidate = Prover(right, self.store, None if revisions else self.cache)
            single = Single(self.bin / "pel-prover")
            self.parts = Prover(single, self.store, self.cache, 256)
            self.builders = self.enter_context(ThreadPoolExecutor(max_workers=JOBS))
            self.delivery = Prover(left, self.store)
            self.template = None
            self.linked_delivery = Prover(left, self.store)
            self.policies = Prover(left, self.store)
            self.clients = Prover(left, self.store)
            self.transforms = Prover(left, self.store)
            self.assemblies = Prover(left, self.store)
            self.linker = read_theory(HERE / "proof/deliver.thy")
            self.layout_linker = read_theory(HERE / "proof/deliver_layout.thy")
            self.compiler = Compiler(self.bin / "pel-core", self.store, revisions=revisions)
            if revisions:
                self.callback(self.compiler.requests.close)
            self.selector = None
            self.watching = None
            self.callback(self.close_selector)
            self.hashes = tool_hashes(self.compiler.binary, self.bin, theories)
            self.lock = threading.Lock()
        except BaseException:
            self.close()
            raise

    def __exit__(self, *exc):
        if self.receiver and self.receiver.last and not self.receiver.last.done():
            self.receiver.stop()
        return super().__exit__(*exc)

    @property
    def tools(self):
        return toolchain(self.hashes, self.bin, self.compiler.env or os.environ)

    def line(self):
        goals, units = self.stored
        used = f"used for {goals} searches and {units} proofs" if goals or units else "allowed, none counted"
        if self.watching is not None:
            self.observe()
            if self.selector is not None:
                (key, _), _ = self.selector
                if key[2] != settings(self.bin, os.environ):
                    raise switches.Unknown("compiler settings changed during the check, restart this check")
            return self.watching.line(used if self.cache else "off")
        return switches.line(self.bin, used if self.cache else "off")

    def observe(self, opening=False):
        if self.watching is None:
            self.watching = switches.Watch(self.bin, self.compiler.binary, self.hashes)
        self.watching.observe((self.reference.worker, self.candidate.worker, self.receiver), opening)

    def python_worker(self, mode):
        if mode not in self.replayers:
            worker = Worker(
                sys.executable, "-IB", HERE / "check/replay.py", self.checker, mode,
                *(p.sha for p in self.base), env=child(self.bin),
            )
            self.callback(worker.close)
            self.replayers[mode] = worker
        return self.replayers[mode]

    def worker(self, *cmd):
        child = Worker(self.bin / cmd[0], *cmd[1:])
        self.callback(child.close)
        return child

    def close_selector(self):
        if self.selector is not None:
            _, worker = self.selector
            self.selector = None
            worker.close()

    def focus(self, source, name, used, *, names=False):
        env = child(self.bin)
        source, used = bytes(source), tuple(map(bytes, used))
        key = name, len(used), settings(self.bin, env)
        if self.selector is not None and self.selector[0][0] != key:
            self.close_selector()
        opening = self.selector is None
        self.observe(opening)
        if opening:
            self.selector = (key, used), Worker(self.compiler.binary, "edits", name, env=env)
        (_, previous), worker = self.selector
        pipe = worker.process.stdin
        try:
            if opening:
                pipe.write(word(len(used)))
                for data in used:
                    pipe.write(word(len(data)))
                    pipe.write(data)
            elif previous != used:
                changed = [(i, data) for i, data in enumerate(used) if previous[i] != data]
                pipe.write(word(2) + word(len(changed)))
                for i, data in changed:
                    pipe.write(word(i) + word(len(data)))
                    pipe.write(data)
            pipe.write(word(int(names)))
            pipe.write(word(len(source)))
            pipe.write(source)
            pipe.flush()
            status = worker.read(1)
            body = worker.read(worker.count())
            if status not in (b"\x00", b"\x01"):
                raise RuntimeError("invalid selector response")
            if names and status == b"\x00":
                try:
                    body = json.loads(body)
                except ValueError as error:
                    raise RuntimeError("invalid declaration response") from error
            self.selector = (key, used), worker
        except BaseException as error:
            worker.stop()
            self.close_selector()
            if isinstance(error, (OSError, RuntimeError)):
                raise Rejected("the compiler stopped before it could select the function") from error
            raise
        if status == b"\x01":
            raise Rejected(body.decode())
        return body

    def focused_names(self, source, name, used):
        with self.lock:
            return self.focus(source, name, used, names=True)

    def choose(self, source, name, used=(), *, focus=False):
        if focus:
            with self.lock:
                return self.focus(source, name, used)
        request = ("select", source, name, OUTPUT, *used)
        return self.compiler.render(("chosen.pel",), *request)[0]

    def lemmas(self, source, used=()):
        files = ("chosen.pel", "idle.txt")
        text, idle = self.compiler.render(files, "lemmas", source, OUTPUT, *used)
        return text, idle.decode().split()

    def propose(self, source, image, destination, *again):
        again = (*self.asked, *again)
        stored = (self.cache or "-", *again) if self.cache or again else ()
        files = (*SCRIPTS, "reasons.txt", "found.tsv", "origins.tsv", "search.txt")
        if image is None:
            files = (*CONTRACT, "body.bin", "body.txt", *files)
            args = (WHOLE[self.division], source, OUTPUT)
        else:
            files = (*CONTRACT, *files)
            args = (self.division, image, source, OUTPUT)
        first = left_out(self.without, self.plain)
        made = self.compiler.render(files, *first, *args, *stored)
        made = dict(zip(files, made, strict=True))
        head, *reused = made.pop("search.txt").decode().splitlines() or ["0 0"]
        self.stored[0] += int(head.split()[0])
        changed = False
        for name, text in made.items():
            path = destination / name
            if name in SCRIPTS:
                changed |= not path.exists() or path.read_bytes() != text
            if text or name != "origins.tsv" or not path.exists():
                path.write_bytes(text)
        return changed, set(reused), [int(n) for n in head.split()]

    def generate(self, source, image, destination):
        if image is None and self.scalar:
            image, listing = self.compiler.render(
                ("body.bin", "body.txt"), "compile-scalar", source, OUTPUT
            )
            (destination / "body.txt").write_bytes(listing)
        if image is not None:
            (destination / "body.bin").write_bytes(image)
        _, reused, goals = self.propose(source, image, destination)
        frames, again = [], []

        def renew(message):
            found = re.search(r": line \d+: (\w+):", message)
            if found and re.fullmatch(FRAME, found[1]):
                changed = False
                while not changed and frames.count(found[1]) < 2:
                    frames.append(found[1])
                    names = (*frames, *again)
                    try:
                        made = self.propose(source, image, destination, *names)
                    except Rejected as e:
                        note = weakened(frames, found[1])
                        raise Rejected(f"{e}\nnote: {note}", message) from e
                    changed = made[0]
                if changed:
                    self.weakened.append(weakened(frames, found[1]))
                return changed
            if not reused or len(again) > 1:
                return False
            if not again and found and found[1] not in reused:
                return False
            again.append("*" if again or not found else found[1])
            return self.propose(source, image, destination, *frames, *again)[0]

        return renew, goals, again

    def authorize(self, common, folder):
        start = time.perf_counter()
        demands, hit = self.demands.build(
            "demands", common, [(folder / "demands.thy").read_bytes()]
        )
        try:
            checks, cached = self.source.build(
                "source",
                [*common, demands],
                [(folder / "source.thy").read_bytes()],
                "source_valid",
            )
        except Rejected as e:
            rows = [(folder / n).read_text() for n in ("origins.tsv", "reasons.txt")]
            raise explain(e, *rows) from e
        return demands, checks, hit + cached, measure(start)

    def divide(self, common, folder, parts):
        text = (folder / "pieces.thy").read_bytes()
        jobs = {}

        def build(name, script, proves, uses):
            known = [*common, *(jobs[k].result()[0] for k in uses)]
            return self.parts.build(name, known, [script], *proves, piece=True)

        for row in (folder / "pieces.txt").read_text().splitlines():
            name, size, proves, uses = row.split("\t")
            script, text = text[: int(size)], text[int(size) :]
            chosen = [part.split(",") if part else [] for part in (proves, uses)]
            jobs[name] = self.builders.submit(build, name, script, *chosen)
        parts.put(list(jobs.values()))
        failures = [e for job in jobs.values() if (e := job.exception())]
        if failures:
            raise failures[0]
        return [job.result()[0] for job in jobs.values()]

    def doubt(self, common, folder):
        rows = (folder / "reasons.txt").read_text().split("\n")
        left = {row.split("\x1f")[0] for row in rows if row.endswith("\x1fopen")}
        if not left:
            return
        for name in ("pieces.thy", "candidate.thy"):
            text = (folder / name).read_text()
            terms = "\n".join(re.findall(r"^define .*?;$", text, re.M | re.S))
            claims = re.finditer(r"^theorem checked_(\d+): .*?^qed$", text, re.M | re.S)
            for claim in islice((c for c in claims if c[1] in left), DOUBTS):
                try:
                    self.candidate.build("doubt", common, [f"{terms}\n{claim[0]}\n".encode()])
                except Unplaced as e:
                    if re.search(rf": checked_{claim[1]}: (?:line \d+: )?(?:unsolved goal|close:)", str(e)):
                        raise

    def certify(self, common, folder, renew, parts):
        start = time.perf_counter()
        while True:
            try:
                self.doubt(common, folder)
                node, hit = self.candidate.build(
                    "candidate",
                    common,
                    [(folder / "candidate.thy").read_bytes()],
                    "exact_image",
                    pieces=self.divide(common, folder, parts),
                    compact=False if self.division == "traversal" else None,
                )
                return node, hit, measure(start)
            except Rejected as e:
                if not renew(str(e)):
                    files = ("origins.tsv", "reasons.txt")
                    rows = [(folder / name).read_text() for name in files]
                    raise explain(e, *rows, given=self.given) from e

    def declaration(self, signature, linked, source=None, free=False):
        files = ("policy.thy",) if source is None else ("policy.thy", "client.thy")
        if not linked:
            extra = () if source is None else (source, *["18"] * free)
            return self.compiler.render(files, "page", signature, OUTPUT, *extra)
        action = "interface" if source is None else "implement"
        return self.compiler.render(files, action, signature, OUTPUT)

    def check(
        self,
        source,
        image=None,
        output=None,
        *,
        policy=None,
        proof=None,
        prefix=None,
        fold=None,
        interface=None,
        callers=(),
        compact=False,
        callee=False,
        linked=None,
    ):
        if linked is not None and image is None:
            raise Rejected("a linked proof needs the selected machine code")
        policy, relation, interface = choice(policy, prefix, interface, fold)
        if compact and (
            output is None
            or (policy is None and interface is None and relation is None)
        ):
            raise Rejected("compact export requires an output and a client contract")
        if (policy is None) != (proof is None):
            raise Rejected("a policy and its proof must be supplied together")
        with self.lock:
            self.compiler.env = child(self.bin)
            division = self.division
            if relation is not None:
                self.division = "traversal"
            try:
                source = bytes(source)
                callers = chain(interface, callers)
                made = self.attempt(
                    source,
                    frozen(image),
                    output,
                    None if policy is None else (policy, bytes(proof)),
                    relation,
                    interface,
                    compact,
                    callers,
                    callee,
                    linked,
                )
                if image is None and not self.scalar and not callers and not callee:
                    decide(self.cache, source, self.tools, made["Image"], self.plain, self.without)
                return made
            finally:
                self.compiler.env = None
                self.division = division
                for prover in (self.candidate, self.parts):
                    prover.shrink(KEPT)

    def select(self, text):
        self.outline(text.read_bytes(), text.parent)
        return self.refer(text.parent)

    def outline(self, source, folder):
        files = (*CONTRACT, "origins.tsv")
        self.compiler.emit(folder, files, "reference", source, OUTPUT)

    def refer(self, folder):
        text = (folder / "reference.thy").read_bytes()
        self.chosen = b"\ndefine ghosts_chosen " in text
        more = execution_files(text, read=self.read_theory)
        return self.reference.build("reference", self.base, [*more, text])

    def accept(
        self,
        folder,
        proofs,
        source,
        start,
        mode,
        output=None,
        *,
        linked=None,
        compact=False,
        replay=None,
        binary=None,
        **metrics,
    ):
        if binary is None:
            binary = folder / "body.bin"
        if self.group:
            for proof in expand(proofs):
                if stamp(proof.path) != proof.sha:
                    raise Rejected(f"changed proof {proof.path.name}")
        request = {
            "Model": [p.object() for p in self.base],
            "Image": {"Path": str(binary), "SHA256": digest(binary.read_bytes())},
        }
        request.update(
            {key: p.object() for key, p in zip(ROLES, proofs[len(self.base) :])}
        )
        candidate = proofs[len(self.base) + ROLES.index("Candidate")]
        if candidate.pieces:
            request["Pieces"] = [p.object() for p in candidate.pieces]
        if len(proofs) > 12:
            request["Layers"] = [
                {
                    role: p.object()
                    for role, p in zip(LAYER, proofs[i : i + 3], strict=True)
                }
                for i in range(12, len(proofs), 3)
            ]
        if linked is not None:
            path, symbol = linked
            path = Path(path).resolve()
            request["Linked"] = {
                "Path": str(path),
                "SHA256": digest(path.read_bytes()),
                "Symbol": symbol,
            }
            if self.process:
                request["Linked"]["Process"] = True
        if replay is None:
            replay = Replay(self.replay, self.receiver)
        image = binary, request["Image"]["SHA256"]
        try:
            receipt = replay.finish(proofs, request)
        except Rejected as e:
            if self.native is not None and linked is None:
                with contextlib.suppress(Rejected, Undecided):
                    check_native(self.native, proofs, *image)
                    raise Disagreement(
                        f"holrecords accepts, Go refuses: {e.whole}"
                    ) from e
            raise
        self.stored[1] += metrics.get("ReusedUnits", 0)
        receipt.update(
            Input=None if source is None else digest(source),
            Mode=mode,
            TotalMs=measure(start),
            **metrics,
        )
        if self.checker is not None:
            before = time.perf_counter()
            try:
                process = request.get("Linked") if self.process else None
                worker = self.python
                if worker is not None:
                    if len(proofs) == 10:
                        worker = self.python_worker("--serve-execution")
                    elif len(proofs) > 12:
                        worker = None
                hits = check_again(self.checker, proofs, *image, worker=worker, process=process)
            except Rejected as e:
                raise Disagreement(f"Go accepts, Python refuses: {e.whole}") from e
            receipt.update(Python=True, PythonMs=measure(before))
            if self.python is not None:
                receipt["PythonModelHits"] = hits if worker is not None else 0
        if self.native is not None:
            before = time.perf_counter()
            try:
                check_native(self.native, proofs, *image, self.claim)
            except Rejected as e:
                raise Disagreement(f"Go accepts, holrecords refuses: {e.whole}") from e
            receipt.update(Pel=True, PelMs=measure(before))
        if output is not None:
            publish(output, folder, proofs, receipt, request, compact, local=self.local_statement)
        return receipt

    def receive(self, *args, **more):
        try:
            return self.received(*args, **more)
        except Refused as e:
            raise broken(e, DAMAGED) from e

    def received(
        self,
        source,
        bundle,
        *,
        image=None,
        policy=None,
        linked=None,
        prefix=None,
        fold=None,
        interface=None,
        callers=(),
        callee=False,
    ):
        start = time.perf_counter()
        source = frozen(source)
        image = frozen(image)
        bundle = Path(bundle)
        policy, relation, interface = choice(policy, prefix, interface, fold)
        callers = chain(interface, callers)
        if policy is None and relation is None and interface is None:
            if source is None:
                raise Rejected("a local source or contract is required")
            if (bundle / "client.holproof").exists():
                raise Rejected("choose a local policy for the client proof")
        with self.lock, tempfile.TemporaryDirectory(dir=self.store) as name:
            folder = Path(name)
            raw = artifact(bundle / "body.bin", 1 << 20) if image is None else image
            (folder / "body.bin").write_bytes(raw)
            proofs = self.submission(bundle, folder, source, policy, relation, interface, callers, callee)
            return self.accept(
                folder,
                proofs,
                source,
                start,
                "received",
                linked=linked,
                **({"Relation": digest(relation[1])} if relation is not None else {}),
                **({"Interface": digest(interface)} if interface is not None else {}),
                **({"CallerInputs": [digest(c) for c in callers]} if callers else {}),
            )

    def reference_proofs(self, folder, source):
        text = folder / "input.pel"
        text.write_bytes(source)
        reference, _ = self.select(text)
        demands, _ = self.demands.build(
            "demands", [*self.base, reference], [(folder / "demands.thy").read_bytes()]
        )
        return reference, demands

    @staticmethod
    def supplied(bundle, folder):
        def load(role):
            target = folder / (role + ".holproof")
            content = artifact(bundle / target.name, 1 << 31)
            if folder != bundle:
                target.write_bytes(content)
            return Proof(target, digest(content), "")

        return load

    @staticmethod
    def machine_proofs(bundle, supplied):
        source = supplied("source")
        pieces = []
        while (bundle / f"{PIECE.format(len(pieces))}.holproof").exists():
            pieces.append(supplied(PIECE.format(len(pieces))))
        pieces = tuple(replace(p, piece=True) for p in pieces)
        return source, replace(supplied("candidate"), pieces=pieces), supplied("delivery")

    @contextlib.contextmanager
    def pinned_source(self, bundle):
        if (bundle / "client.holproof").exists():
            raise Rejected("choose a local policy for the client proof")
        with tempfile.TemporaryDirectory(dir=self.store) as name:
            folder = Path(name)
            image = artifact(bundle / "body.bin", 1 << 20)
            (folder / "body.bin").write_bytes(image)
            fixed = self.machine_proofs(bundle, self.supplied(bundle, folder))
            previous = proofs = None

            def place(source, program, symbol):
                nonlocal previous, proofs
                start = time.perf_counter()
                with self.lock:
                    if source != previous:
                        reference = self.reference_proofs(folder, source)
                        proofs = [*self.base, *reference, *fixed]
                        previous = source
                    target = folder / "program"
                    target.write_bytes(program)
                    try:
                        return self.accept(folder, proofs, source, start, "received", linked=(target, symbol))
                    except Refused as error:
                        raise broken(error, DAMAGED) from error

            yield image, place

    def submission(self, bundle, folder, source, policy, relation, interface, callers, callee):
        proofs = list(self.base)
        supplied = self.supplied(bundle, folder)
        if source is None:
            proofs.extend(supplied(k) for k in ("reference", "demands"))
        else:
            proofs.extend(self.reference_proofs(folder, source))
        proofs.extend(self.machine_proofs(bundle, supplied))
        if interface is not None:
            policy = self.declaration(interface, callee or bool(callers))[0]
        if relation is not None:
            policy, _ = self.compiler.relation(relation)
        if policy is not None:
            chosen, _ = self.policies.build("policy", self.base, [policy])
            proofs.extend([chosen, supplied("client")])
        for i, decl in enumerate(callers, 1):
            saved = CALLER
            hint = bundle / f"saved{i}"
            if i < len(callers) and hint.exists():
                saved = artifact(hint, 3).decode("ascii", "replace")
                if saved not in (LEAF, CALLER):
                    raise Rejected(f"invalid register convention for caller {i}")
            (selected,) = self.compiler.render(
                ("policy.thy",), "caller", str(i), decl, OUTPUT, saved
            )
            node, _ = self.policies.build(f"policy{i}", self.base, [selected])
            proofs.extend([node, supplied(f"caller{i}"), supplied(f"assembly{i}")])
        return proofs

    def linked_execution(self, bundle, source, image):
        with self.lock:
            proofs = self.submission(bundle, bundle, source, None, None, None, (), False)
            for i in range(len(self.base), len(self.base) + 2):
                proof = proofs[i]
                path = bundle / proof.path.name
                shutil.copyfile(proof.path, path)
                proofs[i] = replace(proof, path=path)
        expected = digest(source), digest(image)

        def place(current, linked, image=None):
            with self.lock, contextlib.ExitStack() as files:
                binary = bundle / "body.bin"
                actual = digest(current), digest(binary.read_bytes())
                if actual != expected:
                    raise Rejected("the selected source or image changed")
                if image is not None and digest(image) != expected[1]:
                    temp = files.enter_context(tempfile.TemporaryDirectory(dir=self.store))
                    binary = Path(temp) / "body.bin"
                    binary.write_bytes(image)
                try:
                    return self.accept(
                        bundle, proofs, current, time.perf_counter(), "received", linked=linked, binary=binary
                    )
                except Refused as error:
                    raise broken(error, DAMAGED) from error

        return place

    def linked_claim(self, bundle, interface, image):
        with self.lock:
            proofs = self.submission(bundle, bundle, None, None, None, interface, (), False)
            policy = proofs[-2]
            target = bundle / "policy.holproof"
            shutil.copyfile(policy.path, target)
            proofs[-2] = replace(policy, path=target)
        signature = digest(interface)
        image_id = digest(image)

        def place(linked):
            with self.lock:
                if digest((bundle / "body.bin").read_bytes()) != image_id:
                    raise Rejected("the selected image changed")
                try:
                    return self.accept(bundle, proofs, None, time.perf_counter(), "received",
                                       linked=linked, Interface=signature)
                except Refused as error:
                    raise broken(error, DAMAGED) from error

        return place

    def layer(self, folder, level, source, dependency, saved, place):
        (folder / f"caller{level}.pel").write_bytes(source)
        outputs = (
            "policy.thy",
            "interface.peli",
            "caller.thy",
            "assembly.thy",
            "front.bin",
            "origins.tsv",
            "saved",
        )
        results = self.compiler.render(
            outputs,
            "caller",
            str(level),
            source,
            OUTPUT,
            dependency.read_bytes(),
            saved,
            place,
        )
        *files, kept = results
        kept = kept.decode("ascii")
        if kept != CALLER:
            (folder / f"saved{level}").write_text(kept)
        for name, data in zip(outputs, files, strict=False):
            path = Path(name)
            (folder / f"{path.stem}{level}{path.suffix}").write_bytes(data)
        return files[0], kept

    def link(self, folder, proofs, callers):
        hits = 0
        binary = folder / "body.bin"
        image = binary.read_bytes()
        (folder / "leaf.bin").write_bytes(image)
        listing = folder / "body.txt"
        if listing.exists():
            listing.rename(folder / "leaf.txt")
        previous = folder / "interface.peli"
        saved = LEAF
        for level, src in enumerate(callers, 1):
            place = "outer" if level == len(callers) else "inner"
            selected, saved = self.layer(folder, level, src, previous, saved, place)
            policy, hit = self.policies.build(f"policy{level}", self.base, [selected])
            hits += hit
            proofs.append(policy)
            try:
                caller, hit = self.transforms.build(
                    f"caller{level}",
                    dependencies(proofs),
                    [(folder / f"caller{level}.thy").read_bytes()],
                    f"transforms{level}",
                )
            except Rejected as e:
                where = explain(e, (folder / f"origins{level}.tsv").read_text())
                text, own = str(where), src.decode()
                if not text.startswith("line "):
                    heads = [m.start(1) for m in re.finditer(r"^\s*(fn)\b", own, re.M)]
                    text = f"line {own.count(chr(10), 0, max(heads, default=0)) + 1}: {text}"
                raise Rejected(f"caller {level}, {text}", where.inner) from e
            hits += hit
            proofs.append(caller)
            assembled, hit = self.assemblies.build(
                f"assembly{level}",
                proofs,
                [(folder / f"assembly{level}.thy").read_bytes()],
                f"assembled{level}",
            )
            hits += hit
            proofs.append(assembled)
            previous = folder / f"interface{level}.peli"
            image = (folder / f"front{level}.bin").read_bytes() + image
        binary.write_bytes(image)
        return hits

    def fallback(self, source, output, client, *rest):
        with contextlib.ExitStack() as work:
            backup = None
            if output is not None:
                parent = destination(output).parent
                folder = work.enter_context(tempfile.TemporaryDirectory(dir=parent))
                backup = Path(folder) / "scalar"
            start = len(self.weakened)
            self.plain = "vectors"
            made = self.twice(source, None, backup, client, *rest)
            scalar = self.places, self.found, self.chosen
            notes = self.weakened[start:]
            del self.weakened[start:]
            try:
                self.plain = "haste"
                return self.twice(source, None, output, client, *rest)
            except Rejected as e:
                self.plain = "vectors"
                self.places, self.found, self.chosen = scalar
                self.weakened[start:] = notes
                reason = first_condition(e)
                note = "the longer search failed to prove the optimized code"
                self.weakened.append(f"{note} ({reason})" if reason else note)
                if backup is not None:
                    backup.rename(destination(output))
                return made

    def attempt(self, source, image, output, client, *rest):
        self.places, self.given, self.plain = "", image is not None, ""
        start = len(self.weakened)
        reason = ""
        try:
            try:
                return self.twice(source, image, output, client, *rest)
            except Rejected as error:
                original = self.optimized_image(source) if image is None else None
                if original is None:
                    raise
                reason = first_condition(error)
                del self.weakened[start:]
                return self.fallback(source, output, client, *rest, (original, reason))
        except Unplaced as e:
            if client is None:
                told = Rejected(placed(str(e), self.places, self.given), str(e))
                raise filled(told, e) from e
            text = re.sub(r"^/\S*/(policy|client)0\.thy", r"the \1", str(e))
            raise Rejected(text) from e
        except Refused as e:
            raise broken(e, placed("", self.places, self.given)) from e
        except Rejected as error:
            if not reason or not self.plain or str(error).startswith(reason):
                raise
            switch = left_out(self.without, self.plain)[1]
            note = f"  This retry used --without {switch}. The initial search stopped at {reason}."
            raise Rejected(f"{error}\n{note}", error.inner) from error

    def open(self, source, name):
        """The first claim of this function for which the search finds no proof, the called functions known by their contracts."""
        files = "open.txt", "origins.tsv", "reasons.txt"
        stored = (self.cache,) if self.cache else ()
        for plain in ("", "vectors"):
            rest = left_out(self.without, plain)
            missing, *rows = (text.decode() for text in self.compiler.render(files, *rest, "open", source, name, OUTPUT, *stored))
            if not missing:
                return None
            told = explained(Unplaced(f"checked_{missing.split()[0]}: "), *rows, False)
            if not self.optimized_image(source):
                break
        return str(told)

    def optimized_image(self, source):
        try:
            rows, body = self.compiler.render(
                ("facts.txt", "body.bin"), *left_out(self.without, ""), "compile", source, OUTPUT
            )
        except Rejected:
            return None
        if any(b"\tone by one\t" not in row for row in rows.splitlines()):
            return digest(body)
        return None

    def twice(self, *args):
        provers = (self.candidate, self.parts)
        for prover in provers:
            prover.restart()
        try:
            return self._check(*args)
        except Refused:
            if not any(prover.reused for prover in provers):
                raise
        for prover in provers:
            prover.renew()
        return self._check(*args)

    def _check(
        self, source, image, output, client, relation, interface, compact, callers, callee, linked, retry=None
    ):
        start = time.perf_counter()
        calls, hits_before = self.compiler.calls, self.compiler.hits
        with (
            tempfile.TemporaryDirectory(dir=self.store) as name,
            Replay(self.replay, self.receiver) as replay,
        ):
            folder = Path(name)
            text = folder / "input.pel"
            text.write_bytes(source)
            if interface is not None:
                (folder / "interface.peli").write_bytes(interface)
                client = self.declaration(interface, callee or bool(callers), source)
            if relation is not None:
                (folder / "relation.pel").write_bytes(relation[1])
                client = self.compiler.relation(relation, source)
            if self.receiver.last is None:
                replay.start(self.base)
            renew, goals, renewed = self.generate(source, image, folder)
            selection = {}
            if retry is not None and not self.scalar:
                initial, reason = retry
                selection["Selection"] = {
                    "InitialImage": initial,
                    "Image": digest((folder / "body.bin").read_bytes()),
                    "Without": left_out(self.without, self.plain)[1],
                    **({"Reason": reason} if reason else {}),
                }
            self.places = (folder / "reasons.txt").read_text()
            if any(b"18 admitted expected" in (folder / name).read_bytes() for name in CONTRACT):
                if interface is None:
                    raise Rejected("line 1: the code writes x16 or x17, and only the claim of a contract file leaves them free")
                client = self.declaration(interface, callee or bool(callers), source, True)
            rows = (folder / "found.tsv").read_text().splitlines()
            self.found = [tuple(row.split("\t", 2)) for row in rows]
            prepared = measure(start)
            reference, ref_hit = self.refer(folder)
            common = [*self.base, reference]
            if not ref_hit:
                replay.start(common)
            parts = queue.SimpleQueue()
            certificate = self.pool.submit(self.certify, common, folder, renew, parts)
            certificate.add_done_callback(lambda _: parts.put(None))
            try:
                demands, checks, hits, safety = self.authorize(common, folder)
                if hits < 2 and not certificate.done():
                    replay.start([*common, demands, checks])
                replay.follow([*common, demands, checks], parts)
            finally:
                certificate.exception()
            candidate, hit, machine = certificate.result()
            proofs = [*common, demands, checks, candidate]
            if client is not None and (not hit or hits < 2):
                replay.start(proofs)
            join_start = time.perf_counter()
            layout = b"theorem exact_image: layouts request\n" in (folder / "candidate.thy").read_bytes()
            if client is not None or layout:
                linker = self.layout_linker if layout else self.linker
                delivered, shared = self.linked_delivery.build(
                    "delivery", proofs, [linker], "delivered_layout" if layout else "delivered"
                )
            else:
                shared = self.template is not None
                if not shared:
                    self.template, _ = self.delivery.build(
                        "delivery", proofs, [self.linker], "delivered"
                    )
                delivered = self.template
            proofs.append(delivered)
            join = measure(join_start)
            if client is not None:
                policy_text, proof_text = client
                (folder / "policy.thy").write_bytes(policy_text)
                (folder / "client.thy").write_bytes(proof_text)
                policy, hit1 = self.policies.build("policy", self.base, [policy_text])
                proofs.append(policy)
                try:
                    binding, hit2 = self.clients.build(
                        "client", proofs, [proof_text], "applies"
                    )
                except Rejected as e:
                    kind = "interface" if interface is not None else None
                    kind = relation[0] if relation is not None else kind
                    for own, mark, text in UNFIT:
                        if own == kind and re.search(mark, str(e)):
                            raise Rejected(opened(self.places) + text, str(e)) from e
                    raise
                proofs.append(binding)
                hits += int(hit1) + int(hit2)
            if callers:
                hits += self.link(folder, proofs, callers)
            if self.heard:
                self.heard(measure(start) / 1000)
            return self.accept(
                folder,
                proofs,
                source,
                start,
                "external" if image is not None else "compiled",
                output,
                compact=compact,
                linked=linked,
                replay=replay,
                PreparationMs=prepared,
                CompilerJobs=self.compiler.calls - calls,
                CompilerHits=self.compiler.hits - hits_before,
                ReusedUnits=self.candidate.reused + self.parts.reused,
                Units=self.candidate.asked + self.parts.asked,
                ReusedGoals=goals[0],
                Goals=goals[1],
                RenewedGoals=len(renewed),
                SourceMs=safety,
                MachineMs=machine,
                ReusedBuilds=int(ref_hit) + hits + int(hit),
                TemplateReused=shared,
                DeliveryMs=join,
                **selection,
                **({"Relation": digest(relation[1])} if relation is not None else {}),
                **({"Interface": digest(interface)} if interface is not None else {}),
                **({"CallerInputs": [digest(c) for c in callers]} if callers else {}),
            )


def destination(output):
    output = Path(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists() or output.is_symlink():
        raise FileExistsError(f"destination already exists: {output}")
    return output


def publish(output, folder, proofs, receipt, request, compact, *, local=False):
    output = destination(output)
    with tempfile.TemporaryDirectory(dir=output.parent) as parent:
        target = Path(parent) / "export"
        target.mkdir()
        write_bundle(target, folder, proofs, receipt, request, compact, local=local)
        target.rename(output)


def write_bundle(output, folder, proofs, receipt, request, compact, *, local=False):
    if local and (compact or len(proofs) != len(MODEL) + 5):
        raise Rejected("expected a source proof without a client contract")
    for source in folder.iterdir():
        if local and source.name not in ("body.bin", "input.pel", "reference.thy", "demands.thy"):
            continue
        if compact and source.name == "interface.peli" and not request.get("Layers"):
            shutil.copyfile(source, output / "contract.peli")
        if source.name == "body.bin" or source.stem.startswith("saved") or not compact:
            shutil.copyfile(source, output / source.name)
    entries = list(request["Model"])
    for role in ROLES:
        if role == "Candidate":
            entries.extend(request.get("Pieces", ()))
        if role in request:
            entries.append(request[role])
    for x in request.get("Layers", ()):
        entries.extend(x[name] for name in LAYER)
    for p, entry in zip(expand(proofs), entries, strict=True):
        if local and p.path.stem in (*MODEL, "reference", "demands"):
            continue
        if compact and (p.path.stem in MODEL or p.path.stem.startswith("policy")):
            continue
        target = output / p.path.name
        shutil.copyfile(p.path, target)
        if stamp(target) != p.sha:
            raise RuntimeError("a proof changed before publication")
        entry["Path"] = p.path.name
    if digest((output / "body.bin").read_bytes()) != receipt["Image"] or (
        not compact and digest((output / "input.pel").read_bytes()) != receipt["Input"]
    ):
        raise RuntimeError("program changed before publication")
    if compact:
        return
    if not local:
        request["Image"]["Path"] = "body.bin"
        (output / "request.json").write_text(json.dumps(request, indent=2) + "\n")
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


SYSTEM = "macos" if sys.platform == "darwin" else "linux"


@dataclass(frozen=True)
class Sources:
    source: bytes
    modules: tuple[tuple[Path, bytes], ...]

    def imports(self):
        return [text for _, text in self.modules]

    def entry(self, compiler, name):
        action = "select" if name in public(self.source) else "project"
        chosen, = compiler.render(
            ("chosen.pel",), action, self.source, name, OUTPUT, *self.imports()
        )
        return chosen


def module_names(text):
    return tuple(re.findall(r"^use (\w+)[;:]", text.decode(), re.MULTILINE))


def sources(path, system=SYSTEM, *, read=Path.read_bytes, names=module_names):
    found = {}
    source = read(path)

    def visit(text):
        for name in names(text):
            if name not in found:
                near = path.with_name(name + ".pel")
                for folder in ("lib", "examples"):
                    near = near if near.exists() else HERE / folder / f"{name}.pel"
                own = HERE / "system" / (system + ".pel") if name == "system" else near
                data = source if own == path else read(own)
                found[name] = (own, data)
                visit(data)

    visit(source)
    return Sources(source, tuple(found.values()))


def used_files(path, system=SYSTEM):
    return [file for file, _ in sources(path, system).modules]


def imports(path, system=SYSTEM):
    return sources(path, system).imports()


def public(source):
    return re.findall(r"^[ \t]*pub\s+fn\s+(\w+)", source.decode(), re.MULTILINE)


def only(source):
    names = public(source)
    if len(names) == 1:
        return names[0]
    if names:
        raise Rejected(f"choose a function with --function: {', '.join(names)}")
    raise Rejected("the file has no public function, write 'pub fn' before one")


def main():
    parser = argparse.ArgumentParser(
        description="Check one function against an independently chosen reference"
    )
    parser.add_argument("source", type=Path, nargs="?")
    parser.add_argument("--bin", type=Path, default=ROOT / "target/release")
    parser.add_argument("--function", help="choose one function of the source")
    parser.add_argument(
        "--image",
        type=Path,
        help="supply leaf machine code on build or the complete image on receipt",
    )
    parser.add_argument(
        "--caller",
        type=Path,
        action="append",
        default=[],
        help="append one caller, using source to build or a declaration to receive",
    )
    parser.add_argument(
        "--relation",
        type=Path,
        action="append",
        default=[],
        help="make a fold available to every source and declaration",
    )
    parser.add_argument(
        "--lemmas",
        action="store_true",
        help="also prove the lemmas of the source that no function uses",
    )
    parser.add_argument("--out", type=Path)
    parser.add_argument("--python", action="store_true")
    parser.add_argument(
        "--claim", type=Path, help="write the proved claim, with --records"
    )
    parser.add_argument(
        "--records", action="store_true", help="check with holrecords, the checker in Pel, too"
    )
    parser.add_argument("--compact", action="store_true")
    parser.add_argument(
        "--verbose", action="store_true", help="with an error, show the inner step too"
    )
    choose = parser.add_mutually_exclusive_group()
    choose.add_argument("--policy", type=Path)
    choose.add_argument("--interface", type=Path)
    parser.add_argument("--callee", action="store_true", help="with --interface: for callers that are proved apart, without stack or tables")
    choose.add_argument("--prefix", type=Path, metavar="RELATION")
    choose.add_argument("--fold", type=Path, metavar="RELATION")
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--receive", type=Path, metavar="BUNDLE")
    parser.add_argument("--linked", nargs=2, metavar=("EXECUTABLE", "SYMBOL"))
    args = parser.parse_args()
    if not args.source and not args.receive:
        parser.error("supply a source when building a function")
    if args.function and not args.source:
        parser.error("--function requires a source")
    if args.linked and not args.receive:
        parser.error("--linked requires --receive")
    if args.receive and (args.proof or args.out or args.compact):
        parser.error("--receive cannot export or take a proof script")
    relations = [path.read_bytes() for path in args.relation]

    def text(path):
        return declare(relations, path.read_bytes()) if path else None

    source = text(args.source)
    interface = text(args.interface)
    callers = [text(path) for path in args.caller]
    image = args.image.read_bytes() if args.image else None
    policy = args.policy.read_bytes() if args.policy else None
    prefix = args.prefix.read_bytes() if args.prefix else None
    fold = args.fold.read_bytes() if args.fold else None
    with Session(
        args.bin,
        ROOT / "prover/theories",
        ROOT / "hol/check.py" if args.python else None,
        native=choose_native(args),
        claim=args.claim,
    ) as session:
        extra, idle = None, []
        if args.source and not args.receive:
            extra, idle = session.lemmas(source, imports(args.source))
        name = args.function
        if args.source and not name and public(source):
            name = only(source)
        whole = bool(name) and name in public(source)
        if name:
            source = session.choose(source, name, imports(args.source))
        if args.receive:
            receipt = session.receive(
                source,
                args.receive,
                image=image,
                policy=policy,
                linked=args.linked,
                prefix=prefix,
                fold=fold,
                interface=interface,
                callers=callers,
                callee=args.callee,
            )
        else:
            proof = args.proof.read_bytes() if args.proof else None
            receipt = session.check(
                source,
                image,
                args.out,
                policy=policy,
                proof=proof,
                compact=args.compact,
                prefix=prefix,
                fold=fold,
                interface=interface,
                callers=callers,
                callee=args.callee,
            )
        if args.lemmas and extra:
            session.check(extra)
        elif idle:
            names = ", ".join(idle)
            text = f"no function uses these lemmas, they are not proved: {names}"
            print(f"note: {text}; use --lemmas", file=sys.stderr)
        if name and not whole:
            note = f"'{name}' is private: it is proved, but the result does not name it"
            print(f"note: {note}", file=sys.stderr)
        for note in session.weakened:
            print(f"note: {note}; this is a gap in the prover", file=sys.stderr)
        if session.chosen:
            text = "the claim holds only for starts with ghosts that meet 'requires'"
            print(f"note: {text}, see ghosts_chosen in reference.thy", file=sys.stderr)
        print(session.line(), file=sys.stderr)
        print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    try:
        main()
    except Rejected as e:
        sys.exit(e.whole if "--verbose" in sys.argv else str(e))
    except (OSError, switches.Unknown) as e:
        sys.exit(str(e))
