import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description="Check a replacement against the original upcase policy.")
    parser.add_argument("tools", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    tools = args.tools.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True)
    policy = out / "reviewed.json"
    pack = out / "candidate.pack"
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env["PEL_CACHE"] = str(ROOT / "build/ga-cache")
    env["PEL_OPT"] = "basic"
    pel = tools / "bin/pel"

    def run(*command):
        subprocess.run([pel, *command], env=env, check=True)

    with tempfile.TemporaryDirectory(prefix="pel-demo-") as tmp:
        app = shutil.copytree(tools / "share/pel/examples/upcase", Path(tmp) / "hello")
        (app / "pel.toml").write_text("step_limit = [26, 24]\n")
        run("build", app)
        run("approve", app)
        env["PEL_APPROVED"] = "1"
        run("build", app)
        run("policy", app, "-o", policy)
        old = (app / "build/hello.linux").read_bytes()
        del env["PEL_OPT"]
        src = app / "main.pel"
        src.write_text(src.read_text().replace("if 97 <= c && c <= 122", "if 96 < c && c < 123"))
        run("build", app)
        run("pack", app, "-o", pack)
        verifier = tools / "bin/pel-verify"
        checked = out / "checked.elf"
        report = subprocess.check_output([verifier, pack, "--policy", policy, "--extract", checked, "--json"],
                                         env=dict(PATH="/nonexistent", TMPDIR=tmp), cwd=out)
        data = json.loads(report)
        if "program_step_limit" not in data["checked_theorems"]:
            raise SystemExit("replacement lacks the approved step limit")
        if not data["verified"] or checked.read_bytes() != (app / "build/hello.linux").read_bytes() or checked.read_bytes() == old:
            raise SystemExit("replacement verification failed")
        (out / "verification.json").write_bytes(report)
    guest = subprocess.check_output([sys.executable, "-I", "-B", ROOT / "hol/linux.py", "--receiver",
                                     tools / "share/pel/linux-arm64/pel-verify", pack, policy], text=True)
    print(guest.strip())
    if data["elf_sha256"] not in guest or "PEL LINUX PASS 8" not in guest:
        raise SystemExit("Linux demo differs")


if __name__ == "__main__":
    main()
