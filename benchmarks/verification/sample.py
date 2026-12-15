import argparse
from collections import Counter
import json
from pathlib import Path
import runpy
import signal
import sys
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checker", type=Path)
    parser.add_argument("listing", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--interval", type=float, default=0.003)
    args = parser.parse_args()
    checker = str(args.checker.resolve())
    namespace = runpy.run_path(checker)
    functions, locations, inclusive = Counter(), Counter(), Counter()

    def sample(_, frame):
        seen = set()
        while frame is not None:
            if frame.f_code.co_filename == checker:
                name = frame.f_code.co_name
                if not seen:
                    functions[name] += 1
                    locations[f"{name}:{frame.f_lineno}"] += 1
                seen.add(name)
            frame = frame.f_back
        inclusive.update(seen)

    sys.setrecursionlimit(1_000_000)
    signal.signal(signal.SIGPROF, sample)
    start, cpu = time.monotonic(), time.process_time()
    signal.setitimer(signal.ITIMER_PROF, args.interval, args.interval)
    try:
        namespace["graph"](args.listing)
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
    samples = sum(functions.values())
    if not samples:
        raise SystemExit("empty profile")
    for group in functions, locations, inclusive:
        print(" ".join(f"{k}={v / samples:.1%}" for k, v in group.most_common(12)), file=sys.stderr)
    data = dict(samples=samples, wall_s=time.monotonic() - start, cpu_s=time.process_time() - cpu,
                functions=functions, locations=locations, inclusive=inclusive, version=sys.version)
    args.output.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
