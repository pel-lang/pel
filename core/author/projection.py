from collections import OrderedDict
from contextlib import suppress

from program import counted, exchange
from verify import Worker, child, public, settings, word


class Projection:
    def __init__(self, session, entry):
        self.session = session
        self.entry = entry
        self.worker = None
        self.files = None
        self.previous = ()
        self.recent = OrderedDict()
        self.used = 0

    def ready(self, session, entry):
        if session is not self.session or entry != self.entry:
            return False
        compiler = session.compiler
        env = compiler.env or child(compiler.home)
        options = settings(compiler.home, env)
        opening = self.worker is None
        if opening:
            try:
                self.worker = Worker(compiler.binary, "projections", entry, env=env)
            except OSError:
                return False
            session.callback(self.worker.close)
            self.options = options
        session.observe(opening)
        if self.worker.process.poll() is not None:
            self.stop()
        return not self.worker.stopped and self.options == options

    def stop(self):
        self.files = None
        if self.worker:
            with suppress(OSError):
                self.worker.stop()

    def inventory(self, session, entry, files):
        self.files = None
        if entry not in public(files.source) or not self.ready(session, entry):
            return None
        self.recalled = self.recent.get(files)
        if self.recalled is not None:
            self.recent.move_to_end(files)
            self.files = files
            return self.recalled[1]
        return self.load(files)

    def load(self, files):
        self.files = self.recalled = None
        used = files.imports()
        request = b"M" + word(len(used)) + counted(files.source) + b"".join(map(counted, used))
        try:
            if exchange(self.worker, request) is not None:
                return None
            self.content = self.worker.read(self.worker.count())
            self.files = files
            return self.content
        except (OSError, RuntimeError):
            self.stop()
            return None

    def remember(self, files, names, bodies):
        if files in self.recent:
            self.used -= self.recent.pop(files)[0]
        size = len(files.source) + sum(map(len, files.imports())) + len(self.content)
        size += sum(map(len, bodies)) + sum(map(len, names))
        budget = self.session.compiler.budget
        if size <= budget:
            while self.used + size > budget or len(self.recent) >= 256:
                self.used -= self.recent.popitem(last=False)[1][0]
            self.recent[files] = size, self.content, names, bodies
            self.used += size

    def bodies(self, session, entry, files, names):
        if not names or self.files != files or not self.ready(session, entry):
            return None
        names = tuple(names)
        if self.recalled is not None:
            _, _, requested, replies = self.recalled
            if names == requested:
                return replies
            if self.load(files) is None:
                return None
        request = b"B" + word(len(names)) + b"".join(counted(n.encode()) for n in names)
        try:
            if exchange(self.worker, request) is not None:
                return None
            if self.worker.count() != len(names):
                raise RuntimeError("unexpected number of projected functions")
            bodies = []
            for i, name in enumerate(names):
                status = self.worker.read(1)
                if status in (b"\0", b"\1"):
                    body = status + self.worker.read(self.worker.count())
                elif status == b"\2" and i < len(self.previous) and self.previous[i][0] == name:
                    body = self.previous[i][1]
                else:
                    raise RuntimeError("unexpected function projection")
                bodies.append(body)
            replies = tuple(bodies)
            self.previous = tuple(zip(names, replies, strict=True))
            self.remember(files, names, replies)
            return replies
        except (OSError, RuntimeError):
            self.stop()
            return None
