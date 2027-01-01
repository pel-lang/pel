from multiprocessing import connection, get_context
import os
import re
import signal
import sys
import tempfile
import time

from contract import CHANGES

LITERAL = re.compile(r"//[^\n]*|b?\"(?:\\.|[^\"\\])*\"|b?'(?:\\.|[^'\\])'")
WORDS = re.compile(rf"\b(?:requires|ensures|{CHANGES}|releases|invariant|decreases|example|stack|with|cleared)\b(?=\s*[\w(!])")
ITEM = re.compile(
    r"^(pub fn|inline fn|system fn|spec fn|fn|lemma|pub const|const|pub enum|enum|pub struct|struct|layout|system|use)\b\s*(\w*)",
    re.M,
)
SLOWEST = 20
GRACE = 10


def mask(text):
    return LITERAL.sub(lambda m: re.sub(r"[^\n]", " " if m[0].startswith("//") else "0", m[0]), text)


def closing(text, at):
    depth = 0
    for i in range(at, len(text)):
        depth += (text[i] in "([{") - (text[i] in ")]}")
        if depth == 0:
            return i
    return len(text)


def section(text, at):
    before = text[:at].rstrip()[-1:]
    return WORDS.match(text, at) and (before.isalnum() or before in "_)]},")


def clauses(text, at, stop):
    parts, start, i = [], at, at
    while i < stop:
        if text[i] in "([":
            i = closing(text, i) + 1
            continue
        fresh = not (text[i - 1].isalnum() or text[i - 1] == "_")
        if fresh and re.match(r"(?:if|else)\b", text[i:]):
            i = closing(text, text.index("{", i)) + 1
            continue
        if text[i] in "{;" or fresh and section(text, i):
            break
        if text[i] == ",":
            parts.append((start, i))
            start = i + 1
        i += 1
    parts.append((start, i))
    return [(a + len(text[a:b]) - len(text[a:b].lstrip()), a + len(text[a:b].rstrip())) for a, b in parts], i


class Item:
    def __init__(self, text, found, stop):
        self.kind, self.name, self.start = found[1], found[2], found.start()
        self.public = self.kind == "pub fn"
        i = found.end()
        while i < stop and text[i] not in "{;":
            if text[i] in "([":
                i = closing(text, i)
            elif re.match(r"(?:if|else)\b", text[i:]) and not (text[i - 1].isalnum() or text[i - 1] == "_"):
                i = closing(text, text.index("{", i))
            i += 1
        self.body = min(i, stop)
        self.stop = closing(text, i) + 1 if i < stop and text[i] == "{" else self.body


class Piece:
    def __init__(self, item, kind, start, stop, word=None):
        self.item, self.kind, self.start, self.stop, self.word = item, kind, start, stop, word
        self.inside = start > item.body

    @property
    def key(self):
        return self.start, self.stop


class Source:
    def __init__(self, text):
        self.text, self.masked = text, mask(text)
        found = list(ITEM.finditer(self.masked))
        ends = [m.start() for m in found[1:]] + [len(text)]
        items = [Item(self.masked, m, end) for m, end in zip(found, ends)]
        self.items = {i.name: i for i in items if i.kind in ("pub fn", "fn", "inline fn", "lemma")}
        self.specs = {i.name: i for i in items if i.kind == "spec fn"}
        self.lemmas = {name for name, i in self.items.items() if i.kind == "lemma"}
        self.callers = {name: set() for name in self.items}
        for name, item in self.items.items():
            for called in set(re.findall(r"\b(\w+)\s*\(", self.masked[item.body : item.stop])):
                if called in self.items and called != name:
                    self.callers[called].add(name)
        self.able = [n for n, i in self.items.items() if i.kind in ("pub fn", "fn")]
        public = {n for n in self.able if self.items[n].public}
        self.goals = [n for n in self.able if n in public or not self.reaching(n) & {*self.able}]
        reached = {n for n in self.able if self.reaching(n) & public}
        self.goals += [n for n in self.able if n not in self.goals and n not in reached and self.lost(n)]
        self.pieces = sorted((p for i in self.items.values() for p in self.found(i)), key=lambda p: p.start)

    def found(self, item):
        text, begin = self.masked, item.start
        for m in re.finditer(rf"\b(requires|ensures|{CHANGES}|invariant)\b", text[begin : item.stop]):
            at = begin + m.end()
            if item.name in self.goals and at < item.body:
                continue
            for a, b in clauses(text, at, item.stop)[0]:
                yield Piece(item, m[1], a, b, begin + m.start())
        body = text[item.body : item.stop]
        for m in re.finditer(r"(?<=[{};])\s*(assert|snapshot(?=\s+[A-Za-z_]\w*\s*=(?!=))|induction)\b[^;]*;", body):
            yield Piece(item, m[1], item.body + m.start(1), item.body + m.end())
        for m in re.finditer(r"(?<=[{};])\s*((?:forall\b[^;{}:]*:\s*)*(\w+)\s*\()", body):
            if m[2] in self.lemmas:
                stop = text.index(";", closing(text, item.body + m.end() - 1)) + 1
                yield Piece(item, "lemma", item.body + m.start(1), stop)

    def reaching(self, name, seen=None):
        seen = set() if seen is None else seen
        for caller in self.callers[name] - seen:
            seen.add(caller)
            self.reaching(caller, seen)
        return seen

    def claims(self):
        for item in sorted((self.items[n] for n in self.goals), key=lambda i: i.start):
            words = re.finditer(rf"\b(requires|ensures|{CHANGES})\b", self.masked[item.start : item.body])
            held = {"requires": 0, "ensures": 0}
            for m in words:
                held.setdefault(m[1], 0)
                held[m[1]] += len(clauses(self.masked, item.start + m.end(), item.stop)[0])
            if any(held.values()):
                yield item, held

    def lost(self, name):
        return not self.reaching(name) & {*self.goals}

    def idle(self):
        able = {name for name, i in self.items.items() if i.kind != "lemma"}
        return sorted((n for n in self.lemmas if not self.reaching(n) & able), key=lambda n: self.items[n].start)

    def without(self, pieces):
        text, gone = self.text, {p.key for p in pieces}
        lists = {}
        for p in self.pieces:
            if p.word is not None:
                lists.setdefault(p.word, []).append(p)
        cuts = [(p.start, p.stop) for p in pieces if p.word is None]
        for word, parts in lists.items():
            kept = [p for p in parts if p.key not in gone]
            if len(kept) == len(parts):
                continue
            if not kept:
                end = parts[-1].stop
                end += len(re.match(r"\s*,", self.masked[end:])[0]) if re.match(r"\s*,", self.masked[end:]) else 0
                cuts.append((word, end))
                continue
            for n, p in enumerate(parts):
                if p.key in gone:
                    before = [q for q in parts[:n] if q.key not in gone]
                    cuts.append((p.start, parts[n + 1].start) if not before else (parts[n - 1].stop, p.stop))
        for a, b in sorted(cuts, reverse=True):
            text = text[:a] + text[b:]
        while True:
            empty = re.search(r"(?<=[{};])\s*if [^{};]*\{\s*\}(?!\s*else)", mask(text))
            if not empty:
                return text
            text = text[: empty.start()] + text[empty.end() :]

    def line(self, at):
        return self.text.count("\n", 0, at) + 1

    def told(self, piece):
        return " ".join(self.text[piece.start : piece.stop].split())


def work(pipe, binaries, theories, used):
    os.setsid()
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    from verify import Rejected, Session

    with Session(binaries, theories) as session:
        pipe.send(None)
        while True:
            text, goals = pipe.recv()
            made, why = {}, ""
            try:
                for goal in goals:
                    made[goal] = session.check(session.choose(text, goal, used))["Image"]
            except Rejected as e:
                why = str(e) or "refused"
            except Exception as e:
                why = f"{type(e).__name__}: {e}"
            pipe.send((made, why))


class Workers:
    def __init__(self, count, *given):
        self.context, self.given, self.workers = get_context("spawn"), given, []
        self.folder = tempfile.TemporaryDirectory()
        self.old = os.environ.get("TMPDIR")
        os.environ["TMPDIR"] = self.folder.name
        for _ in range(count):
            self.start()

    def start(self):
        ours, theirs = self.context.Pipe()
        child = self.context.Process(target=work, args=(theirs, *self.given), daemon=True)
        child.start()
        theirs.close()
        self.workers.append([ours, child, "starting", None, time.monotonic()])

    def stop(self, worker):
        self.workers.remove(worker)
        for kill in (os.killpg, os.kill):
            try:
                kill(worker[1].pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        worker[1].join()
        worker[0].close()

    def close(self):
        while self.workers:
            self.stop(self.workers[-1])
        if self.old is None:
            os.environ.pop("TMPDIR", None)
        else:
            os.environ["TMPDIR"] = self.old
        self.folder.cleanup()

    def run(self, tasks, deadline, longest):
        ready, open_tasks = [], 0

        def go_on(task, answers=None):
            nonlocal open_tasks
            try:
                questions = task[0].send(answers)
            except StopIteration:
                open_tasks -= 1
                return
            task[1:] = [[None] * len(questions), len(questions)]
            ready[:0] = [(task, n, question) for n, question in enumerate(questions)]
            if not questions:
                go_on(task, [])

        for generator in reversed(tasks):
            open_tasks += 1
            go_on([generator, None, 0])
        while open_tasks and time.monotonic() < deadline:
            for worker in self.workers:
                if worker[2] is None and ready:
                    task, n, question = ready.pop(0)
                    worker[0].send(question)
                    worker[2:] = ["busy", (task, n), time.monotonic()]
            until = min([deadline] + [w[4] + longest for w in self.workers if w[3]])
            heard = connection.wait([w[0] for w in self.workers], max(0, until - time.monotonic()))
            for worker in list(self.workers):
                late = worker[3] and time.monotonic() - worker[4] > longest
                if worker[0] not in heard and not late:
                    continue
                asked, lost = worker[3], worker[0] not in heard
                try:
                    answer = ({}, "too slow") if lost else worker[0].recv()
                except EOFError:
                    if worker[2] == "starting":
                        raise RuntimeError("a prover did not start") from None
                    answer, lost = ({}, "the prover stopped"), True
                if lost:
                    self.stop(worker)
                    self.start()
                else:
                    worker[2:] = [None, None, 0]
                if asked:
                    task, n = asked
                    task[1][n] = answer
                    task[2] -= 1
                    if not task[2]:
                        go_on(task, task[1])
        for worker in [w for w in self.workers if w[3]]:
            self.stop(worker)
            self.start()
        return not open_tasks


class Search:
    def __init__(self, text, workers, deadline):
        self.source, self.workers, self.deadline = Source(text), workers, deadline
        self.longest = 600
        self.images, self.why, self.times = {}, {}, {}
        self.tried, self.alone, self.gone, self.sets = set(), [], [], {}
        self.able, self.goals = self.source.able, self.source.goals

    def run(self, *tasks, more=0):
        return self.workers.run(tasks, self.deadline + more, self.longest)

    def first(self, goal):
        begin = time.monotonic()
        ((made, why),) = yield [(self.source.text.encode(), [goal])]
        self.images |= made
        self.why[goal] = why
        self.times[goal] = time.monotonic() - begin

    def start(self):
        done = self.run(*(self.first(goal) for goal in self.goals))
        failed = next((g for g in self.goals if self.why.get(g)), None)
        if failed or not done:
            return failed or self.goals[0]
        self.run(*(self.first(name) for name in self.able if name not in self.goals))
        self.longest = max(SLOWEST, 2 * max(self.times.values()))
        return None

    def witness(self, name, every=True, seen=()):
        if name in self.images:
            return {name}
        near = sorted(self.source.callers[name] - {*seen, name})
        found = [self.witness(n, every, (*seen, name)) for n in near]
        if every or self.source.items[name].kind != "lemma":
            return set().union(*found)
        return min(filter(None, found), key=lambda names: sum(self.times[n] for n in names), default=set())

    def concerned(self, piece):
        name = piece.item.name
        if piece.inside or piece.kind == "requires":
            return self.witness(name, False)
        near = self.source.callers[name] - {name}
        return set().union(*(self.witness(n) for n in near)) or self.witness(name)

    def question(self, base, pieces):
        goals = {g for p in pieces for g in self.concerned(p)}
        return self.source.without([*base, *pieces]).encode(), sorted(goals, key=lambda n: self.source.items[n].start)

    def same(self, question, answer):
        made, why = answer
        return not why and all(made.get(g) == self.images[g] for g in question[1])

    def trial(self, base, sets):
        questions = [self.question(base, pieces) for pieces in sets]
        answers = yield questions
        return [self.same(q, a) for q, a in zip(questions, answers)]

    def singles(self, pieces):
        able = [p for p in pieces if self.concerned(p)]
        good = yield from self.trial(self.gone, [[p] for p in able])
        self.tried |= {p.key for p in pieces}
        return [p for p, ok in zip(able, good) if ok]

    def together(self, base, pieces, keep):
        left, step = list(pieces), len(self.workers.workers)
        while left:
            sizes = sorted({max(1, -(-len(left) * n // step)) for n in range(1, step + 1)})
            good = yield from self.trial(base, [[*keep, *left[:n]] for n in sizes])
            best = max((n for n, ok in zip(sizes, good) if ok), default=0)
            keep += left[:best]
            left = left[best:]
            if sizes[0] == 1 and left and (best == 0 or best + 1 in sizes):
                left = left[1:]
            elif best == 0:
                left, step = list(left), max(step, len(left))

    def body(self, name, pieces):
        found = yield from self.singles(pieces)
        self.alone += found
        yield from self.together(list(self.gone), found, self.sets.setdefault(name, []))

    def contracts(self, pieces):
        found = yield from self.singles(pieces)
        self.alone += found
        self.outer += found

    def whole(self, pieces, held):
        question = self.source.without(pieces).encode(), self.goals
        (answer,) = yield [question]
        if self.same(question, answer):
            held.append(True)

    def settle(self, pieces, more=0):
        if len(pieces) == len(self.gone):
            return True
        held = []
        self.run(self.whole(pieces, held), more=more)
        if held:
            self.gone = pieces
        return bool(held)

    def gather(self, groups):
        groups = [g for g in groups if g]
        if self.settle([*self.gone, *(p for g in groups for p in g)], GRACE):
            return
        if len(groups) > 1 and time.monotonic() < self.deadline:
            self.gather(groups[: len(groups) // 2])
            self.gather(groups[len(groups) // 2 :])

    def round(self, left):
        self.outer, self.sets = [], {}
        groups = {}
        for piece in left:
            groups.setdefault(piece.item.name if piece.inside else "", []).append(piece)
        outer = groups.pop("", [])
        order = sorted(groups, key=lambda n: len(groups[n]))
        tasks = [self.body(n, groups[n]) for n in order]
        tasks += [self.contracts([p]) for p in outer]
        done = self.run(*tasks)
        self.gather([self.sets.get(name, []) for name in order])
        if not done:
            return False
        keep = []
        done = self.run(self.together(list(self.gone), sorted(self.outer, key=lambda p: p.start), keep))
        self.gather([[p] for p in keep])
        return done

    def all(self):
        left = self.source.pieces
        while left:
            before = {p.key for p in self.gone}
            if not self.round(left):
                return False
            now = {p.key for p in self.gone}
            changed = {p.item.name for p in self.gone if p.key not in before and not p.inside}
            left = [p for p in self.source.pieces if p.key not in now and p.item.name in changed]
        return True


def search(text, used, binaries, theories, seconds, jobs=None):
    jobs = jobs or max(1, min(12, (os.cpu_count() or 2) - 2))
    workers = Workers(jobs, binaries, theories, used)
    try:
        made = Search(text, workers, time.monotonic() + seconds)
        failed = made.start()
        done = not failed and made.all()
        return made, failed, done
    finally:
        workers.close()


if __name__ == "__main__":
    sys.exit("run 'pel check FILE --unneeded'")
