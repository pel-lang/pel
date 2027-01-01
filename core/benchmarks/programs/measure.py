import json
import math
import os
import sys
from statistics import geometric_mean, median
import time


def invoke(command, stdout, stderr, env, timed, stdin=os.devnull):
    argv = list(map(str, command))
    with open(stdin, "rb") as src, stdout.open("wb") as out, stderr.open("wb") as err:
        actions = [(os.POSIX_SPAWN_DUP2, f.fileno(), fd) for fd, f in enumerate((src, out, err))]
        if timed:
            start = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)
        pid = os.posix_spawn(argv[0], argv, env, file_actions=actions)
        _, status, usage = os.wait4(pid, 0)
        if timed:
            elapsed = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW) - start
    result = dict(status=os.waitstatus_to_exitcode(status))
    if timed:
        peak = usage.ru_maxrss // 1024 if sys.platform == "darwin" else usage.ru_maxrss
        result.update(wall_ns=elapsed, user_s=usage.ru_utime, system_s=usage.ru_stime,
                      wait4_peak_kib=peak, major_faults=usage.ru_majflt,
                      minor_faults=usage.ru_minflt, voluntary=usage.ru_nvcsw, involuntary=usage.ru_nivcsw)
    return result


def orders(names):
    n = len(names)
    rows = []
    for start in range(n):
        rows.append([names[(start + ((i + 1) // 2 if i % 2 else -i // 2)) % n] for i in range(n)])
    if n % 2:
        rows += [row[::-1] for row in rows]
    return rows * math.ceil(12 / len(rows))


def schedule(groups):
    rounds = {name: orders(names) for name, names in groups.items()}
    cases = list(groups)
    for rep in range(max(map(len, rounds.values()))):
        first = rep % len(cases)
        for case in cases[first:] + cases[:first]:
            if rep < len(rounds[case]):
                for position, variant in enumerate(rounds[case][rep]):
                    yield case, rep, position, variant


def paired(current, reference):
    ratios = sorted(a / b for a, b in zip(current, reference, strict=True))
    n = len(ratios)
    tail = k = 0
    while (tail + math.comb(n, k)) * 40 <= 2**n:
        tail += math.comb(n, k)
        k += 1
    return dict(median=median(ratios), ci95=[ratios[k - 1], ratios[-k]], wins=sum(x < 1 for x in ratios))


def summarize(cases, groups, samples, rss):
    results = {}
    by_program = {}
    for case in cases:
        name = case.name
        rows = {variant: [] for variant in groups[name]}
        for row in samples:
            if row["case"] == name:
                rows[row["variant"]].append(row)
        expected = list(range(len(orders(groups[name]))))
        if any([s["round"] for s in run] != expected for run in rows.values()):
            raise ValueError(f"missing or out-of-order samples for {name}")
        wall = {v: [s["wall_ns"] for s in run] for v, run in rows.items()}
        stats = {}
        for variant, run in rows.items():
            ns = median(wall[variant])
            cpu = median(s["user_s"] + s["system_s"] for s in run)
            entry = dict(wall_ms=ns / 1e6, cpu_ms=cpu * 1000, peak_kib=rss[name][variant],
                         per_second=case.count * 1e9 / ns, per_cpu_second=case.count / cpu if cpu else None,
                         major_faults=sum(s["major_faults"] for s in run))
            if variant != "pel":
                entry["paired_pel_over_reference"] = paired(wall["pel"], wall[variant])
            stats[variant] = entry
        best_c = min((v for v in rows if v.startswith(("gcc", "clang"))), key=lambda v: median(wall[v]))
        best_rust = min((v for v in rows if v.startswith("rust")), key=lambda v: median(wall[v]))
        best = min((best_c, best_rust), key=lambda v: median(wall[v]))
        ratio = median(wall["pel"]) / median(wall[best])
        results[name] = dict(program=case.program, rounds=len(expected), unit=case.unit, count=case.count,
                             fastest_c=best_c, fastest_rust=best_rust, fastest=best, variants=stats,
                             pel_over_fastest=ratio)
        by_program.setdefault(case.program, []).append(ratio)
        paired_ratio = stats[best]["paired_pel_over_reference"]
        low, high = paired_ratio["ci95"]
        print(f"{name:<21} {stats['pel']['wall_ms']:8.3f}  {best:<17} {stats[best]['wall_ms']:8.3f}  "
              f"{ratio:6.3f}   {paired_ratio['median']:6.3f}  [{low:.3f}, {high:.3f}]")
    means = {app: geometric_mean(values) for app, values in by_program.items()}
    overall = geometric_mean(means.values())
    print(f"Equal-weight geometric mean across programs {overall:.3f}")
    return dict(cases=results, program_ratios=means, pel_over_fastest=overall)


def measure(out, cases, groups, cpu, run):
    lookup = {case.name: case for case in cases}
    rss = {}
    for case in cases:
        rss[case.name] = {}
        for variant in groups[case.name]:
            run(case, variant, memory=True)
            rss[case.name][variant] = int((out / "rss").read_text())
    samples = []
    with (out / "samples.jsonl").open("x") as log:
        for name, rep, position, variant in schedule(groups):
            if os.sched_getaffinity(0) != cpu:
                raise ValueError("CPU affinity changed")
            row = run(lookup[name], variant, timed=True)
            row.update(round=rep, position=position)
            print(json.dumps(row), file=log, flush=True)
            samples.append(row)
    print("Case                    Pel ms  Best reference       Ref ms   Ratio   Paired  95% interval")
    return summarize(cases, groups, samples, rss)
