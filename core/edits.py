import contextlib
import hashlib
import json
import os
import tempfile
import threading
from dataclasses import dataclass
from functools import partial
from pathlib import Path
from types import SimpleNamespace

import contract
import definitions
import program
from author.execution import RetainedExecution
from author.projection import Projection
from author.watch import Dependencies
from contract import Unsaid
from verify import ROOT, Rejected, Session, Sources, Worker, child, digest, public, settings


def identity(files):
    token = hashlib.sha256()
    for path, contents in ((None, files.source), *files.modules):
        for block in (os.fsencode(path) if path else b"", contents):
            token.update(len(block).to_bytes(8, "big"))
            token.update(block)
    return token.hexdigest()


@dataclass
class Revision:
    number: int
    files: Sources | str
    snapshot: str | None
    image: bytes | None = None
    bodies: tuple[bytes, ...] | None = None

    def event(self, name, **fields):
        return dict(event=name, revision=self.number, snapshot=self.snapshot,
                    program_status="open", **fields)


class Translator:
    def __init__(self, session):
        self.session = session
        self.worker = None
        self.saved = {}
        self.used = 0

    def stop(self):
        if self.worker:
            with contextlib.suppress(OSError):
                self.worker.stop()

    def ready(self):
        compiler = self.session.compiler
        env = compiler.env or child(compiler.home)
        options = settings(compiler.home, env)
        if self.worker is None:
            self.worker = Worker(compiler.binary, "definitions", env=env)
            self.session.callback(self.worker.close)
            self.options = options
            self.session.observe(opening=True)
        return not self.worker.stopped and self.options == options

    def query(self, request, count):
        worker = self.worker
        try:
            if program.exchange(worker, request) is not None:
                return None
            return tuple(worker.read(worker.count()) for _ in range(count))
        except (OSError, RuntimeError):
            if worker.stopped:
                raise
            self.stop()
            return None

    def ask(self, action, text, *args, used=()):
        if not used and self.ready():
            request = None
            if action == "names" and not args:
                request = b"N" + program.counted(text.encode())
            elif action == "told" and len(args) == 1:
                request = b"T" + program.counted(text.encode()) + program.counted(args[0].encode())
            if request is not None and (answer := self.query(request, 1)):
                return json.loads(answer[0])
        return contract.ask(action, text, *args, used=used)

    def read(self, name, source):
        if not self.ready():
            return None
        old = self.saved.get(name)
        if old and source == old[0]:
            return old[1]
        result = self.query(b"D" + program.counted(source), 3)
        if result is None:
            return None
        if old:
            self.used -= self.saved.pop(name)[2]
        size = len(source) + sum(map(len, result))
        if self.used + size <= self.session.compiler.budget:
            self.saved[name] = source, result, size
            self.used += size
        return result


class Checks:
    scope = "definitions"

    def __init__(self, binaries, entry, names, output, current, structured):
        self.binaries = binaries
        self.entry = entry
        self.names = names
        self.output = output
        self.current = current
        self.display = SimpleNamespace(program=output, json=structured, watch=True)
        self.condition = threading.Condition()
        self.thread = threading.Thread(target=self.run)
        self.session = None
        self.translator = None
        self.latest = None
        self.serial = 0
        self.closed = False

    def __enter__(self):
        self.thread.start()
        return self

    def __exit__(self, *exc):
        with self.condition:
            self.closed = True
            self.latest = None
            self.condition.notify_all()
        self.thread.join(0.2)
        session = self.session
        if self.thread.is_alive() and session:
            translator = self.translator
            if translator:
                translator.stop()
            for worker in (session.reference.worker, session.candidate.worker, session.receiver):
                with contextlib.suppress(OSError):
                    worker.stop()
        self.thread.join()

    def begin(self, files):
        with self.condition:
            self.serial += 1
            key = identity(files) if isinstance(files, Sources) else None
            self.latest = job = Revision(self.serial, files, key)
            if not self.names:
                job.bodies = ()
            self.condition.notify_all()

        if not self.names:
            return None

        def offer(parts):
            with self.condition:
                if self.latest is not job or job.bodies is not None:
                    raise RuntimeError("unexpected selection for this revision")
                if parts and [name for name, _ in parts] != self.names:
                    raise RuntimeError("the compiler selected different definitions")
                job.bodies = tuple(b"\0" + source for _, source in parts)
                self.condition.notify_all()

        return offer

    def finish(self, status, image=None, reused=0, total=0):
        with self.condition:
            job = self.latest
            if status is not None:
                if self.display.json:
                    result = job.event("build", built=image is not None)
                    if image is not None:
                        result.update(executable=digest(image), reused=reused, functions=total)
                    else:
                        result.update(reason=status)
                    print(json.dumps(result), flush=True)
                else:
                    print(status, flush=True)
            if image is None:
                self.latest = None
            else:
                job.image = image
            self.condition.notify_all()

    def pending(self, previous):
        with self.condition:
            self.condition.wait_for(lambda: self.closed or (
                self.latest is not None and self.latest is not previous and self.latest.bodies is not None
            ))
            return self.latest

    def installed(self, job):
        with self.condition:
            self.condition.wait_for(lambda: self.latest is not job or job.image is not None)
            return self.latest is job

    def report(self, job, **fields):
        if not self.installed(job):
            return
        fields.pop("program_status", None)
        fields.update(scope=self.scope, executable=digest(job.image))
        result = job.event(self.scope, **fields)
        try:
            if self.current() != job.files or self.output.read_bytes() != job.image:
                return
        except OSError:
            return
        with self.condition:
            if self.latest is job:
                definitions.show(self.display, result)

    def run(self):
        job = None
        while (job := self.pending(job)) is not None:
            try:
                with tempfile.TemporaryDirectory() as folder, Session(
                    self.binaries, ROOT / "prover/theories", revisions=True
                ) as session:
                    self.session = session
                    root = Path(folder)
                    self.translator = Translator(session)
                    targets = [definitions.Target(n, root / str(i), self.translator)
                               for i, n in enumerate(self.names)]
                    while job is not None:
                        self.evaluate(job, session, targets, root / "program")
                        job = self.pending(job)
            except Exception as error:
                if job is not None:
                    self.report(job, accepted=False, reason=f"proof worker stopped: {error}")
            finally:
                self.translator = None
                self.session = None

    def evaluate(self, job, session, targets, program):
        if self.latest is not job:
            return
        try:
            session.observe()
            if job.bodies and self.entry in public(job.files.source):
                bodies = job.bodies
            else:
                bodies = definitions.program_bodies(session, self.entry, job.files, self.names)
        except (Rejected, Unsaid, OSError) as error:
            self.report(job, accepted=False, reason=str(error))
            return
        prepared = []
        for target, body in zip(targets, bodies, strict=True):
            if self.latest is not job:
                return
            try:
                prepared.append(target.prepare(session, body))
            except (Rejected, Unsaid, OSError) as error:
                prepared.append(str(error))
        if not self.installed(job):
            return
        program.write_bytes(job.image)
        reports = []
        for name, bind in zip(self.names, prepared, strict=True):
            if self.latest is not job:
                return
            try:
                if isinstance(bind, str):
                    raise Rejected(bind)
                report = bind(program, job.image)
            except (Rejected, Unsaid, OSError) as error:
                report = dict(symbol=name, accepted=False, reason=str(error))
            reports.append(report)
        session.observe()
        self.report(job, accepted=all(r["accepted"] for r in reports), definitions=reports)


class RetainedChecks(Checks):
    scope = "retained"

    def __init__(self, binaries, entry, names, output, current, structured):
        super().__init__(binaries, entry, names, output, current, structured)
        self.inputs = Dependencies(binaries, None)
        self.args = SimpleNamespace(
            command="check", retained=entry, entry=entry, execution="execution", isolate=(),
            infer_stack=False, watch=True, program=output, out=None,
        )

    def run(self):
        job = None
        while (job := self.pending(job)) is not None:
            try:
                revision = self.inputs.revision()
                with tempfile.TemporaryDirectory() as folder, RetainedExecution(
                    self.binaries, ROOT / "prover/theories", revisions=True,
                    read_theory=self.inputs.confirm(revision),
                ) as session:
                    self.session = session
                    self.inputs.confirm_compiler(session.compiler.binary)
                    self.translator = Projection(session, self.entry)
                    root, targets = Path(folder), {}
                    while job is not None:
                        if self.inputs.revision() != revision:
                            raise Rejected("the checker inputs changed, restart this build")
                        self.evaluate(job, session, targets, root, revision)
                        job = self.pending(job)
            except Exception as error:
                if job is not None:
                    self.report(job, accepted=False, reason=f"proof worker stopped: {error}")
            finally:
                self.session = None

    def evaluate(self, job, session, targets, root, revision):
        try:
            members = definitions.inventory(session, self.entry, job.files, service=self.translator)
            if not self.installed(job):
                return
            result = definitions.group(
                session, self.args, targets, (job.files, None, job.image),
                root, None, partial(definitions.program_bodies, service=self.translator),
                members, lambda: self.latest is job,
            )
            if result is None:
                return
            if self.inputs.revision() != revision:
                raise Rejected("the checker inputs changed during the proof")
        except (Rejected, Unsaid, OSError) as error:
            self.report(job, accepted=False, reason=str(error))
            return
        self.report(job, **result)
