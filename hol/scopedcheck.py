from pathlib import Path
import re
import runpy


ROOT = Path(__file__).resolve().parents[1]
OC = runpy.run_path(str(ROOT / "hol/outcomecheck.py"))
F = OC["FW"]["F"]
require, digest = F["require"], F["digest"]


def invalid_inputs():
    for key, body, why in [
        ("twice", "defer a.free(b); defer a.free(b);", "scheduled for release"),
        ("manual", "defer a.free(b); a.free(b);", "scheduled for release"),
        ("transfer", "defer a.free(b); let c = move b;", "scheduled for release"),
        ("moved", "let c = move b; defer a.free(b);", "was moved"),
        ("freed", "a.free(b); defer a.free(b);", "was freed"),
        ("unknown", "defer a.free(c);", "not an allocation of a"),
        ("branch", "if k == 0 { defer a.free(b); }", "inconsistent"),
        ("order", "defer a.free(b); with c = a.alloc(0, 1) { return 0; } else {}", "free the last allocation"),
        ("loop", "while k == 1 invariant k == 1 { defer a.free(b); break; }", "preserve ownership"),
        ("capture", "let pel__cleanup_result = 2;", "reserved"),
    ]:
        source = (f"pub fn main(a: &mut arena [u8], k: usize) -> (r: usize) ensures r == 0 {{ "
                  f"with b = a.alloc(0, k) {{ {body} return 0; }} else {{ return 0; }} }}")
        yield key, {"main.pel": source}, why
    yield "escape", {"main.pel": """pub fn main(a: &mut arena [u8]) -> (p: own a) {
        with b = a.alloc(0, 1) { defer a.free(b); return b; } else { return; }
    }"""}, "scheduled for release"


def scoped(s):
    library = s.example("fallible")
    env = dict(OC["FW"]["SETTINGS"], PEL_FACTS="auto", PEL_CACHE=str(s.work / "scoped-cache"), PEL_JOBS="1")
    policy = s.share / "hol/clients/scoped.policy"
    app, kit, _, built = s.component("scoped", "scoped", policy=policy, tag="scoped", env=env)
    info, roots, _, _ = record_project(s, app, kit, policy, built, "scoped", "scoped", whole=True)
    return dict(verified=info, package=OC["package"](library), invalid=F["bad_programs"](s, "scoped", invalid_inputs),
                images=F["reject_images"](s, roots["scoped_repeat"], "repeat", "scoped"))


def release_scoped(root, system, logs):
    data = system["scoped"]
    require(data["elapsed_seconds"] > 0 and data["package"] == OC["package"](root / "examples/fallible"),
            "changed cleanup dependencies")
    lib = data["verified"]
    raw, entries, units, _, evidence = F["checked_record_proofs"](root, lib, "scoped", "scoped", 4, whole=True)
    hosts = [v["sha256"] for v in lib["linked"]]
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["phase"] == "scoped" and r["name"] == "scoped"]
    require({"scoped-host", "scoped-host-rust"} <= set(system["linux"]) and lib["translations"] > 0
            and sorted(v["platform"] for v in lib["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and len(set(hosts)) == 4 and all(re.fullmatch("[0-9a-f]{64}", x) for x in hosts)
            and len(guests) == 1 and all(
                r["images"] == hosts and r["linked"] == 4 and r["exports"] == len(entries) and r["policy_sha256"] == digest(raw)
                and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, r in guests),
            "missing scope clients")
    expected = {key: why for key, _, why in invalid_inputs()}
    denied = [("scoped source " + key, why) for key, why in expected.items()]
    code = bytes.fromhex(data["images"]["original"])
    mutations = F["changed_code"](code)
    require(data["invalid"] == expected and [len(code), digest(code)] == units["scoped_repeat"]["image"]
            and data["images"]["rejected"] == {k: digest(v) for k, v in mutations.items()}
            and "update__pel_u8_body" in units["scoped_dispatch"]["bodies"], "changed release proof or mutations")
    denied.extend(("scoped " + change, "buffer_machine differs from ") for change in mutations)
    commands = [c for c in system["commands"] if c["phase"] == "scoped"]
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1
                    for k in ("build scoped", "replay scoped functions"))
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(denied),
            "missing defer check")
    return dict(exports=len(entries), rejections=len(denied), evidence=evidence, independent=lib["independent"],
                bytes={name: v["image"][0] for name, v in units.items()})
