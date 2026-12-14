import argparse
import hashlib
import json
import math
from pathlib import Path
from statistics import median


def require(test, reason):
    if not test:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def distribution(values):
    data = sorted(values)
    require(data and all(math.isfinite(x) and x >= 0 for x in data), "invalid measurement")
    return dict(n=len(data), p50=median(data), p95=data[math.ceil(len(data) * .95) - 1], maximum=data[-1])


def sample(path):
    raw = path.read_bytes()
    run = json.loads(raw)
    require(run["passed"] and run["strict"] and run["budget"]["passed"] and run["functions"] >= 205
            and run["original"] == run["restored"] and run["original"] != run["edited"]
            and all(run[mode].endswith("unchecked: 0") for mode in ("replay", "edit_replay")),
            "expected a complete scale result")
    result = dict(scale_sha256=sha(raw), jobs=run["jobs"], functions=run["functions"], tools=run["tools"],
                  sources_sha256=sha(json.dumps(run["sources"], sort_keys=True).encode()),
                  changed_groups=run["changed_groups"], bytes=run["linked_bytes"],
                  proof_bytes=run["link_proof_bytes"], edited_proof_bytes=run["edited_link_proof_bytes"],
                  original=run["original"], edited=run["edited"], phases={})
    for label in ("cold", "warm", "edit", "invalid", "restore"):
        row, profile = run["measurements"][label], run["profiles"][label]
        hits, total = profile["proof_hits"], profile["proof_requests"]
        require(row["status"] == int(label == "invalid") and 0 <= hits <= total and total > 0
                and all(math.isfinite(row[k]) and row[k] > 0 for k in ("wall_s", "cpu_s", "peak_mib")),
                "invalid timing or cache count at " + label)
        result["phases"][label] = dict(measured=row, stages_s=profile["seconds"], hits=hits, total=total,
                                       body_hits=len(profile["reused_bodies"]), processes=profile["prover_processes"],
                                       groups=profile["link_groups"], slowest=profile["slowest"])
    phases = result["phases"]
    warm, edit = phases["warm"], phases["edit"]
    require(warm["body_hits"] == run["functions"] == edit["body_hits"] + 1,
            "edit did not reuse every unrelated body")
    return result


def loads(path):
    rows = [line.split("\t") for line in path.read_text().splitlines()]
    saved = {Path(row[1]).stem: dict(wall_s=float(row[3]), load_s=float(row[4]), cpu_s=float(row[5]))
             for row in rows if len(row) == 7 and row[0] == "prover" and row[1] and row[-1] == "ok"}
    require(saved and all(0 <= row["load_s"] <= row["wall_s"] for row in saved.values()), "missing prover costs")
    return dict(tsv_sha256=sha(path.read_bytes()), costs=saved)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--scale", type=Path, action="append", required=True)
    parser.add_argument("--edit-tsv", type=Path)
    args = parser.parse_args()
    data = dict(schema="pel-editor-profile-1", samples=[sample(path) for path in args.scale])
    if args.edit_tsv:
        data["separate_prover_run"] = loads(args.edit_tsv)
    args.output.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
