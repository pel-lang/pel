import os
import subprocess
import tempfile
from contextlib import suppress
from dataclasses import dataclass
from pathlib import Path

import application
import component
from contract import Contract, functions
from verify import InstalledCompiler, OUTPUT, Rejected, digest, left_out, sources


@dataclass(frozen=True)
class Plan:
    source: bytes
    image: bytes
    facts: bytes
    stack: int
    inferred: bool
    contract: Contract

    @property
    def origin(self):
        if not self.stack:
            return "none"
        return "inferred" if self.inferred else "declared"

    def describe(self):
        describe_bound(self.contract.name, self.stack, self.origin)
        if self.contract.stacked:
            print(f"the caller also supplies {8 * self.contract.stacked} readable bytes starting at the stack pointer for arguments")
        print(f"image {digest(self.image)}")


def describe_bound(name, size, origin):
    if size:
        print(f"{origin} stack {size} for {name}")
        print(f"the caller must provide {size} readable and writable bytes below a 16-byte aligned stack pointer, disjoint from every slice")
    else:
        print(f"{name} uses no space below the stack pointer")


def infer(binary, files, name, without):
    with tempfile.TemporaryDirectory() as folder:
        compiler = InstalledCompiler(binary, Path(folder))
        selected = files.entry(compiler, name)
        return infer_selected(compiler, selected, name, without)


def infer_selected(compiler, selected, name, without=""):
    outputs = "library.pel", "stack.tsv", "body.bin", "facts.txt"
    source, metadata, image, facts = compiler.render(outputs, *left_out(without, ""), "infer-stack", selected, OUTPUT)
    symbol, size, inferred = metadata.decode().strip().split("\t")
    if name is None:
        name = symbol
    declared = functions(source.decode())
    if symbol != name or list(declared) != [name] or not declared[name].public:
        raise Rejected(f"stack planning changed the selected entry '{name}'")
    contract = declared[name]
    if bool(contract.stack) != bool(int(size)) or inferred == "1" and contract.stack != size:
        raise Rejected("the exported entry does not declare the computed stack bound")
    return Plan(source, image, facts, int(size), inferred == "1", contract)


def publish(outputs):
    installed = []
    with tempfile.TemporaryDirectory(dir=outputs[0][0].parent) as temp:
        try:
            for index, (path, contents) in enumerate(outputs):
                pending = Path(temp) / str(index)
                pending.write_bytes(contents)
                os.link(pending, path)
                installed.append((path, pending))
        except BaseException:
            for path, pending in installed:
                with suppress(FileNotFoundError):
                    if os.path.samestat(path.lstat(), pending.stat()):
                        path.unlink()
            raise


def library(binary, args, files, name, out, plan, header):
    head, source = out.with_suffix(".h"), out.with_suffix(".stack.pel")
    inputs = [args.file, *(path for path, _ in files.modules)]
    paths = (source, head, out)
    application.protect(paths, inputs, args.file, inputs)
    for path in paths:
        if path.exists():
            raise application.Usage(f"{path} exists, choose a fresh output path for --infer-stack")
    command = [binary / "pel-receive", "--object", args.system, name]
    obj = subprocess.run(command, input=plan.image, capture_output=True, check=True).stdout
    if component.extract(obj, name)[1] != plan.image:
        raise Rejected(f"the object does not contain the planned image for '{name}'")
    outputs = [(source, plan.source)]
    if header is not None:
        outputs.append((head, header.encode()))
    if files != sources(args.file, args.system):
        raise application.Usage("build inputs changed while inferring the stack, build again")
    publish([*outputs, (out, obj)])
    plan.describe()
    print(f"wrote the standalone source {source}")
