# Reproduction protocol

## Release verification

Use Git, Python 3.12, Tectonic 0.17.0 and the two [pinned Lean toolchains](../bridge/README.md). From a new clone of this repository, check out the release tag. With Elan the Lean version comes from the nested toolchain file for each package. Otherwise put Lean 4.36.0 first on PATH for the bridge, and 4.33.1 for the older library.

```sh
git checkout --detach v1.0.0
git rev-parse HEAD
git status --porcelain
tmpdir="$(mktemp -d)"
python3 bridge/check.py --theorem --receipt "$tmpdir/collapse.json"
python3 bridge/check.py --consequences --receipt "$tmpdir/bridge.json"
python3 -m venv "$tmpdir/paper"
"$tmpdir/paper/bin/python" -m pip install -r paper/requirements.txt
"$tmpdir/paper/bin/python" paper/build.py --check
```

The checkout should be clean. Compare the commit with the release and `bridge.json`. The focused export and the full export differ. Check each against its own list of roots, the [fixed upstream commit](../bridge/lake-manifest.json), the allowed axioms and both kernel verdicts. The checker needs GitHub access on its first run. The [PDF recipe](../paper/README.md) explains how the source archive, PDF bytes and links are checked.

The [bridge workflow](../.github/workflows/bridge.yml) produces the full JSON receipt. A [separate paper workflow](../.github/workflows/paper.yml) rebuilds all LaTeX papers and verifies the corresponding PDFs. Paper-only edits leave the Lean jobs idle. The [research workflow](../.github/workflows/research.yml) still checks repository consistency and replays registered experiments. Its receipt field `formal` concerns only the historical library.

## Earlier research and the 4.33.1 library

Run `python3 scripts/reproduce.py --formal --output "$tmpdir/research"` from the clean checkout. This checks the original library and the experiments scheduled in its manifest. Check the verdicts separately in the receipt.

## Base checks

Use Python 3.11 or newer. Start from a clean, committed checkout and run:

```sh
python3 scripts/check.py
```

The default check validates registry structure, generated navigation, source
paths, and repository tests. It skips registered research experiments with
`NOT_RUN` unless the `--experiments` option is supplied. It does not silently
turn a skipped research run into a pass.

## Experiment manifest

`experiments/manifest.json` is the experiment runner's canonical input:

```json
{
  "version": 1,
  "experiments": [
    {
      "id": "E001",
      "command": ["{python}", "experiments/foo.py"],
      "timeout_seconds": 60,
      "mode": "acceptance"
    }
  ]
}
```

Each entry must have a registered `Exxx` record. `command` is an argument array;
`{python}` resolves to the selected Python executable. `timeout_seconds` is a
positive bound. `mode` is either `acceptance` or `diagnostic`.

The experiment process must finish with one final JSON line on stdout containing
`status` and `summary`:

```json
{"status":"PASS","summary":"all fixtures matched","cases":12}
```

The allowed statuses are `PASS`, `FAIL`, and `UNKNOWN`. A non-zero process exit
is `FAIL`. A bounded timeout is `UNKNOWN` after the runner terminates the child.
For `acceptance`, every experiment must return `PASS`. For `diagnostic`, an
`UNKNOWN` result is recorded as `INCONCLUSIVE`; it never produces an overall
`PASS`. Any `FAIL` fails the experiment gate.

Run registered experiments into a new, empty output directory:

```sh
python3 scripts/experiments.py --output work/experiment-run
```

The runner writes stdout/stderr logs and a summary receipt containing each experiment's result. Keep these
outputs linked from the corresponding `Exxx` record; do not edit receipts by
hand.

## Fresh-clone reproduction

To reproduce the exact local `HEAD`, with no uncommitted changes:

```sh
python3 scripts/reproduce.py --output /tmp/research-reproduction
```

Reproduction always runs the registered manifest. Add `--formal` to also run
the pinned formal job:

```sh
python3 scripts/reproduce.py \
  --output /tmp/research-reproduction \
  --formal
```

The receipt records the source revision, infrastructure checks, research
experiment results, formal result, commands, limits, and any unavailable scope.
Do not label the entire project reproduced when only infrastructure passed.

`gate` reports whether the required checks satisfied their contracts. The
separate `status` is `INFRASTRUCTURE_ONLY` when neither experiments nor Lean
were run. A successful formal audit is `PASS` even with an empty experiment
manifest. Its named declarations appear in [the Lean inventory](../formal/audit.json). The status is
`INCONCLUSIVE` when diagnostic experiments return `UNKNOWN`. Such a diagnostic
run can exit zero because it ran correctly; inspect its receipt before using
the result. Acceptance experiments returning `UNKNOWN` fail the gate. An
experiment's own `PASS` means only that its stated, bounded checks passed.

Reproduction needs Git and a clean committed checkout. Its output directory
must be new and outside that checkout. Python and optional Lean must already be
installed; the runner does not reproduce the operating system or install tools.
On Linux and macOS, timeouts kill the experiment process group. On Windows,
only the directly launched process is terminated, so avoid spawned child jobs.

Only manifest entries are executed. The receipt lists registered experiment
IDs omitted from the manifest under `not_scheduled`, including historical runs.
Review that coverage before describing a whole research result as reproduced.
