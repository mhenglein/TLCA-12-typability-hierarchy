"""Optional independent comparison. Read #305 at a fixed SHA into an isolated build."""

import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PIN = "5c08f56125558d4cff5a9e28a8d253d1cbfe1822"
SPEC = importlib.util.spec_from_file_location("bridge_check", ROOT / "bridge/check.py")
bridge = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(bridge)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def compare(folder):
    folder = folder.resolve()
    if not folder.is_relative_to((ROOT / "work").resolve()):
        raise ValueError("choose a new directory in work/")
    folder.mkdir(parents=True, exist_ok=False)
    sources = folder / "TLCA12"
    sources.mkdir()
    bridge.run("lake", "build", "TLCA12.WalkCertForms")
    bridge.check_package()
    library = ROOT / "bridge/.lake/build/lib/lean"
    (folder / "TLCA12.olean").symlink_to(library / "TLCA12.olean")
    for lib in (library / "TLCA12").glob("*.olean"):
        if not lib.name.startswith("Decision"):
            (sources / lib.name).symlink_to(lib)
    names = git("ls-tree", "-r", "--name-only", PIN + ":bridge/TLCA12").decode().splitlines()
    files = [s for s in names if s.startswith("Decision") and s.endswith(".lean")]
    if len(files) != 18:
        raise ValueError("wrong #305 module list")
    pending = {}
    for name in files:
        src = git("show", PIN + ":bridge/TLCA12/" + name)
        (sources / name).write_bytes(src)
        pending[name] = {line.split(".")[-1] + ".lean" for line in src.decode().splitlines()
                         if line.startswith("import TLCA12.Decision")}
    (folder / "compare.py").write_bytes(git("show", PIN + ":experiments/finite-shifts/compare.py"))
    (folder / "Examples.lean").write_bytes(git("show", PIN + ":experiments/finite-shifts/Examples.lean"))
    shutil.copyfile(Path(__file__).with_name("Compare.lean"), folder / "Compare.lean")
    # An empty Lake package avoids shadowing TLCA12.Decision* with the
    # checkout's own TLCA12 directory. No project files are overwritten.
    base = bridge.output("lake", "env", "printenv", "LEAN_PATH")
    os.environ["LEAN_PATH"] = str(folder) + os.pathsep + base
    for file in ("lean-toolchain", "nanoda.json"):
        shutil.copyfile(bridge.ROOT / file, folder / file)
    (folder / "lakefile.toml").write_text('name = "walk-comparison"\n')
    bridge.ROOT = folder

    def compile_file(path):
        bridge.run("lake", "env", "lean", "-j1", "-DwarningAsError=true", "-R", str(folder),
                   "-o", str(path.with_suffix(".olean")), str(path))

    while pending:
        name = next(file for file, deps in pending.items() if not deps.intersection(pending))
        compile_file(sources / name)
        del pending[name]
    compile_file(folder / "Examples.lean")
    compile_file(folder / "Compare.lean")
    roots = ["TLCA12.Offset.Pattern." + suffix for suffix in (
        "Decision.Input.correct", "Decision.Input.thresholds", "Decision.Input.magnitude",
        "Pairs.check_iff", "Pairs.judgement", "WalkCert.decideAt_correct", "WalkCert.agrees",
        "WalkCert.onPatterns_correct", "WalkCert.onSingle")]
    receipt = bridge.replay("Compare", roots, folder)
    receipt.update(reference=PIN, head=bridge.output("git", "rev-parse", "HEAD"),
                   clean=not bridge.output("git", "status", "--porcelain"))
    (folder / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    compare(cli.parse_args().folder)
