"""Build the comparison, print dependencies and replay one export twice."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "2225cccf2680b0c17fd527a4fefc0938a7318b00"
UPSTREAM = "https://github.com/Galuisss/fomega-typability-lean.git"
CORE = [
    "FomegaCollapse.collapse", "TLCA12.encodeConv", "TLCA12.encodeTyping",
    "TLCA12.readFits", "TLCA12.lowerRanked", "TLCA12.lower", "TLCA12.collapse",
    "TLCA12.typable_iff", "TLCA12.Controls.openInput", "TLCA12.Controls.polymorphic",
    "TLCA12.Controls.illKinded", "TLCA12.Controls.detour",
    "TLCA12.satOpen", "TLCA12.fromSaturated", "TLCA12.toBinary", "TLCA12.saturated_iff",
    "TLCA12.encodeRanked", "TLCA12.toSaturated", "TLCA12.Controls.partialApplication",
]
EXTRA = ["TLCA12.Consequences." + name for name in
         ("original", "noCritical", "pair", "last", "canonical", "twoProjections")]


def run(*args, **opts):
    return subprocess.run(args, cwd=ROOT, check=True, **opts)


def output(*args):
    return run(*args, stdout=subprocess.PIPE, text=True).stdout.strip()


def check_package():
    [entry] = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if entry["rev"] != PIN or entry["inputRev"] != PIN or entry["url"] != UPSTREAM:
        raise SystemExit("Wrong package or revision in the Lake manifest")
    git = ("git", "-C", ".lake/packages/fomega-typability")
    if output(*git, "rev-parse", "HEAD") != PIN or output(*git, "status", "--porcelain"):
        raise SystemExit("Missing pin or local changes to the external proof")
    print("External proof", PIN, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--consequences", action="store_true",
                     help="Also build the earlier reductions and check their corollaries")
    args = cli.parse_args()
    version = output("lean", "--version")
    print(version, flush=True)
    if "version 4.36.0," not in version:
        raise SystemExit("Use the Lean version pinned in bridge/lean-toolchain")
    module, roots = "TLCA12.Controls", CORE
    run("lake", "build", "--wfail", module)
    check_package()
    if args.consequences:
        module, roots = "TLCA12.Consequences", CORE + EXTRA
        # Older imports use some names deprecated since their pinned Lean 4.33.1.
        run("lake", "build", module)
        run("lake", "env", "lean", "-DwarningAsError=true", "TLCA12/Consequences.lean")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as folder:
        audit = Path(folder) / "Audit.lean"
        audit.write_text(f"import {module}\n" + "".join(f"#print axioms {n}\n" for n in roots))
        run("lake", "env", "lean", "-DwarningAsError=true", str(audit))
        proof = Path(folder) / "proof.ndjson"
        with proof.open("wb") as stream:
            run("lake", "env", "leanexport", module, "--", *roots, stdout=stream)
        run("lake", "env", "leanchecker", "--from-export", str(proof))
        with proof.open("rb") as stream:
            run("lake", "env", "nanoda_bin", "nanoda.json", stdin=stream)


if __name__ == "__main__":
    main()
