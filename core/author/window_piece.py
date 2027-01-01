from pathlib import Path
import re
import tempfile

from author import window
from verify import Proof, Rejected


class _ScopedProver:
    def __init__(self, prover, prefix):
        self.prover = prover
        self.prefix = prefix
        self.names = {}

    def qualify(self, source):
        prefix = self.prefix.encode("ascii")
        for kind, name in re.findall(rb"^[ \t]*(define|primrec|theorem)[ \t]+([\w']+)", source, re.M):
            self.names[name] = prefix + name
            if kind != b"theorem":
                self.names[name + b"_def"] = self.names[name] + b"_def"
        return re.sub(rb"[\w']+", lambda m: self.names.get(m[0], m[0]), source)

    def build(self, name, dependencies, inputs, *exports):
        scripts = [self.qualify(source) for source in inputs]
        qualified = [self.prefix + label for label in exports]
        return self.prover.build(self.prefix + name, dependencies, scripts, *qualified)


def derive(compiler, prover, imports, prefix, block, inputs, output, text, *, clobbers=()) -> tuple[Proof, ...]:
    if not isinstance(prefix, str) or not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", prefix):
        raise Rejected("invalid window prefix")
    site = window.Site(prefix, (0,), len(block), tuple(inputs), (output,), block, {}, clobbers=clobbers)
    source, submit = site.statement(compiler, text)
    scoped = _ScopedProver(prover, prefix)
    policy, _ = scoped.build("policy", imports, [source])
    with tempfile.TemporaryDirectory(dir=prover.store) as package:
        return policy, *submit(scoped, imports, policy, Path(package))
