from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
facts = runpy.run_path(str(HERE / "factbench.py"))
require, common, report, PROVED = (facts[k] for k in ("require", "common", "report", "PROVED"))
base, layouts, budget, sha = (facts[k] for k in ("base", "layouts", "budget", "sha"))


def validate(output, data, schema, expected, inventory, check_interfaces):
    cfg = data["config"]
    require(data["schema"] == schema and data["suite"] == expected and data["inputs"] == inventory
            and type(cfg["quick"]) is bool and cfg == common["settings"](cfg["quick"]), "wrong comparison inputs")
    for batch, jobs in zip(data["rounds"], report["plan"](data["suite"], cfg), strict=True):
        for row, job in zip(batch, jobs, strict=True):
            report["check_sample"](data["suite"], cfg, row, *job)
            for sample in row["rows"].values():
                common["check_runs"](sample, cfg["target_ms"])
    layouts["validate"](data)
    host = data["host"]
    require(tuple(host["cflags"]) == base["CFLAGS"] and tuple(host["rustflags"]) == base["RFLAGS"]
            and host["machine"] == "arm64" and host["system"] == "Darwin"
            and set(data["receipts"]) == set(data["origins"]) == set(PROVED)
            and set(data["images"]) == set(data["builds"]) == set(report["LANES"]), "wrong build matrix")
    budget["check_idle"](data, cfg["rounds"], builds=cfg["builds"] + 1, replay=not cfg["quick"])
    require(data["harness"].keys() == {"driver", "calls", "floor"}
            and len(set(data["harness"].values())) == 3 and all(budget["digest"](v) for v in data["harness"].values())
            and len({data["images"][k]["dispatcher_bytes"] for k in report["LANES"]}) == 1
            and host["tools"].keys() == {"pel", "pel-prover", "pel-check", "pel-verify", "rustc", "clang", "llvm-objdump"}
            and all(budget["digest"](v) for v in host["tools"].values())
            and host["checkers"] == {k: sha(ROOT / "hol" / k) for k in ("check.py", "checkall.py", "guard.py")},
            "wrong callers or checker")
    check_interfaces(data)
    for lane in report["LANES"]:
        selected = data["inputs"]["policies"].get(lane)
        report["check_image"](output, dict(data, inputs=dict(policy=selected)), lane)
    if not cfg["quick"]:
        budget["check_build"](data["crosscheck"]["cost"])
        base["check_replay"](expected["library"], data["crosscheck"]["replay"], "all")
    require(data["summary"] == report["summarize"](data), "incorrect benchmark summary")
