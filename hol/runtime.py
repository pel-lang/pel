import argparse
import hashlib
import json
from pathlib import Path
import platform
import random
import runpy
import statistics
import subprocess
import tempfile
import time

TRIAL = runpy.run_path(str(Path(__file__).with_name("trial.py")))
SEED = 0x2FA3967
WARMUP = 10
PAIRS = 101


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path, tag):
    name = path.name
    record = json.loads((path / "report.log").read_text())
    target, = [r for r in record["targets"] if r["target"] == "macos-arm64"]
    elf, = [r for r in record["targets"] if r["target"] == "linux-arm64"]
    file = path / "producer" / name / "build" / name
    records = TRIAL["REVISIONS" if tag else "TRIAL"] / "results.json"
    historical = json.loads(records.read_text())["cases"][tag + name]
    TRIAL["require"](record["main_fixed"] and record["exact"] and not record["assumptions"]
                     and target["file"] == name and sha(file.read_bytes()) == target["sha256"]
                     and elf["sha256"] == historical["elf"]
                     and sha((path / "receiver/reviewed.json").read_bytes()) == historical["policy"],
                     f"{tag}{name} differs from the checked run")
    return file, target["sha256"]


def measure(roots, name, pairs, rng):
    paths, hashes = zip(load(roots[0] / name, ""), load(roots[1] / "alternate" / name, "alternate/"))
    data = {"packet": b"\xff" + bytes(range(255)), "pad": b"KEY=a=b",
            "hex": b"\xab" * (1 << 19), "decimal": b"8" * ((1 << 20) - 1)}.get(name, b"!" * ((1 << 20) - 1))
    return paired(paths, hashes, data, dict(pairs)[data], rng)


def paired(paths, hashes, data, expected, rng):
    samples = []
    with tempfile.TemporaryFile() as inp, open("/dev/null", "wb") as out:
        inp.write(data)
        inp.flush()

        def check():
            for path, digest in zip(paths, hashes):
                TRIAL["require"](sha(path.read_bytes()) == digest, f"{path} changed")
                inp.seek(0)
                result = subprocess.run([path], stdin=inp, capture_output=True, timeout=10, check=True)
                TRIAL["require"](result.stdout == expected and not result.stderr, f"{path} output changed")

        check()
        for i in range(WARMUP + PAIRS):
            first = rng.randrange(2)
            row = [0, 0, first]
            for j in (first, 1 - first):
                inp.seek(0)
                start = time.perf_counter_ns()
                subprocess.run([paths[j]], stdin=inp, stdout=out, check=True)
                row[j] = time.perf_counter_ns() - start
            if i >= WARMUP:
                samples.append(row)
        check()
    median = statistics.median
    return dict(macos_sha256=hashes, input_bytes=len(data), input_sha256=sha(data), output_bytes=len(expected),
                original_ns=median(a for a, _, _ in samples), alternate_ns=median(b for _, b, _ in samples),
                alternate_faster=sum(b < a for a, b, _ in samples),
                median_pair_delta_ns=median(b - a for a, b, _ in samples), samples=samples)


def main():
    parser = argparse.ArgumentParser(description="Time the two checked implementations per case on macOS ARM64.")
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--revisions", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("use a new output file")
    rng = random.Random(SEED)
    _, vectors = TRIAL["inputs"]()
    result = dict(host=platform.platform(), cpu=subprocess.check_output(
        ["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip(), seed=SEED,
        warmup=WARMUP, pairs=PAIRS, fields=["original_ns", "alternate_ns", "first_index"], cases={})
    for name, pairs in vectors.items():
        row = measure((args.baseline, args.revisions), name, pairs, rng)
        result["cases"][name] = row
        print(f"{name:9s} {row['original_ns'] / 1e6:6.3f} ms  {row['alternate_ns'] / 1e6:6.3f} ms  "
              f"{row['alternate_faster']}/{PAIRS} faster", flush=True)
    with args.output.open("x") as f:
        json.dump(result, f, sort_keys=True)
        f.write("\n")


if __name__ == "__main__":
    main()
