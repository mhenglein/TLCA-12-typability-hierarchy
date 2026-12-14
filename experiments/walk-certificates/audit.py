"""Check the public #306 theorems with the repository's bridge replay policy."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("bridge_check", ROOT / "bridge/check.py")
bridge = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(bridge)


def declarations(file):
    """The scoped sources use one-line theorem headers and named namespaces."""
    ns = []
    for line in file.read_text().splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        if line.startswith("end "):
            if ns.pop() != line.split()[1]:
                raise ValueError(line)
        if line.startswith("theorem "):
            yield ".".join(ns + [line.split()[1]])
    if ns:
        raise ValueError(file)


def audit():
    module = "TLCA12.WalkCert"
    version = bridge.output("lean", "--version")
    if "version 4.36.0," not in version:
        raise ValueError("expected the pinned bridge toolchain")
    bridge.run("lake", "build", module)
    bridge.check_package()
    roots, hashes = [], {}
    for file in sorted((bridge.ROOT / "TLCA12").glob("WalkCert*.lean")):
        roots.extend(declarations(file))
        name = str(file.relative_to(bridge.ROOT))
        bridge.run("lake", "env", "lean", "-j1", "-DwarningAsError=true", name)
        hashes["bridge/" + name] = hashlib.sha256(file.read_bytes()).hexdigest()
    if not roots or len(roots) != len(set(roots)):
        raise ValueError("bad root list")
    with tempfile.TemporaryDirectory(dir=bridge.ROOT / ".lake") as folder:
        result = bridge.replay(module, roots, Path(folder))
    result.update(commit=bridge.output("git", "rev-parse", "HEAD"),
                  clean=not bridge.output("git", "status", "--porcelain"),
                  source_sha256=hashes, module=module, revision=bridge.PIN,
                  toolchain=version, roots=len(roots))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    if args.receipt.exists():
        parser.error("choose a new path for the receipt")
    result = audit()
    with args.receipt.open("x") as f:
        print(json.dumps(result, indent=2, sort_keys=True), file=f)
    print(f"PASS {result['roots']} roots, {result['declarations']} declarations")
