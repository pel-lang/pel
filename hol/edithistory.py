import atexit
import hashlib
import json
from pathlib import Path
import shutil
import tempfile


SOURCE = Path(__file__).resolve().parents[1]


def recorded_project(directory, snapshot, record):
    trial = record["trials"]["checker"]
    files = snapshot["files"]
    if snapshot["schema"] != "pel-checker-snapshot-1" or files.keys() != trial["files"].keys():
        raise ValueError("different historical input inventory")
    for name, text in files.items():
        if Path(name).name != name or not (name == "pel.toml" or name.endswith((".pel", ".peli"))):
            raise ValueError("unexpected historical input path")
        if hashlib.sha256(text.encode()).hexdigest() != trial["files"][name]:
            raise ValueError("different historical input " + name)
    data = snapshot["budget"].encode()
    if hashlib.sha256(data).hexdigest() != record["budget"]["sha256"]:
        raise ValueError("different historical edit budget")
    checker = directory / "examples/checker"
    checker.mkdir(parents=True)
    for name, text in files.items():
        (checker / name).write_bytes(text.encode())
    (directory / "hol").mkdir()
    (directory / "hol/edit.json").write_bytes(data)


def replay_root():
    scratch = tempfile.TemporaryDirectory(prefix="pel-edit-history-")
    atexit.register(scratch.cleanup)
    directory = Path(scratch.name)
    records = SOURCE / "experiments/devloop"
    registered = json.loads((records / "edit-m88.json").read_bytes())
    snapshot = json.loads((records / "checker-source-m88.json").read_bytes())
    recorded_project(directory, snapshot, registered)
    for name in ("editloop", "worker-memory"):
        shutil.copytree(SOURCE / "benchmarks" / name, directory / "benchmarks" / name)
    for name in ("editbudget.py", "candidate.py"):
        shutil.copyfile(SOURCE / "hol" / name, directory / "hol" / name)
    for folder in ("benchmarks", "examples", "hol"):
        for entry in (SOURCE / folder).iterdir():
            link = directory / folder / entry.name
            if not link.exists():
                link.symlink_to(entry, target_is_directory=entry.is_dir())
    for name in ("experiments", "lib", "prover", "pel"):
        (directory / name).symlink_to(SOURCE / name, target_is_directory=True)
    return directory
