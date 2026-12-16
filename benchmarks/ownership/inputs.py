import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIBRARY = "handoff"
OPERATIONS = {"push_all8": 1, "push_all64": 8}
PROVED = ("previous", "pel")
EXAMPLES = {"previous": ("batch", "batchlib", "buf_push_all"), "pel": ("handoff", "handoff", "push_all")}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(data):
    return (json.dumps(data, indent=2, ensure_ascii=False) + "\n").encode()


def inputs(lane):
    module, example, generic = EXAMPLES[lane]
    path = ROOT / "examples" / example
    files = {name: (path / name).read_bytes() for name in
             ("pel.toml", generic + ".pel", *(k + ".pel" for k in OPERATIONS))}
    manifest = json.loads((path / "pel.lib.json").read_bytes())
    if manifest["name"] != module or not OPERATIONS.keys() <= set(manifest["exports"]):
        raise ValueError("missing buffer entry points")
    files["pel.lib.json"] = encode(dict(manifest, name=LIBRARY, exports=list(OPERATIONS)))
    policy = json.loads((ROOT / "hol/clients" / (module + ".policy")).read_bytes())
    if policy["name"] != module:
        raise ValueError("policy names a different library")
    exports = {LIBRARY + "_" + k: policy["exports"][module + "_" + k] for k in sorted(OPERATIONS)}
    return files, encode(dict(policy, name=LIBRARY, exports=exports))


def stage(lane, path):
    files, _ = inputs(lane)
    path.mkdir()
    for name, data in files.items():
        (path / name).write_bytes(data)
    return {name: sha((path / name).read_bytes()) for name in files}


def registers(lane):
    policy = json.loads(inputs(lane)[1])
    frames = json.loads((ROOT / "hol/clients/batch-registers.policy").read_bytes())
    baseline = json.loads(inputs("previous")[1])
    for name in OPERATIONS:
        symbol = LIBRARY + "_" + name
        entry = policy["exports"][symbol]
        old = baseline["exports"][symbol]
        register = frames["exports"]["batch_" + name]
        if any(entry[k] != old[k] for k in ("format", "parameters", "stack_bytes", "model_sha256", "axioms")):
            raise ValueError("unexpected ABI change")
        if entry["theorem_sha256"]["program_machine_code"] != old["theorem_sha256"]["program_machine_code"]:
            raise ValueError("unmatched base machine theorem")
        entry["stack_bytes"] = register["stack_bytes"]
        entry["theorem_sha256"]["program_machine_code"] = register["theorem_sha256"]["program_machine_code"]
        if lane == "previous" and entry != register:
            raise ValueError("unexpected change in slice contract")
    return encode(policy)
