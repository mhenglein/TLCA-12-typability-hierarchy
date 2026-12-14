# Walk certificates

[Proof and scope](../../notes/2026-12-14-walk-certificates.md) ·
[Review](../../reviews/2026-12-14-walk-certificates.md) ·
[Standalone Lean import](../../bridge/TLCA12/WalkCert.lean)

## Decide a finite input

Use Python 3.11 or newer, from the repository root. The solver and
independent checker need only the standard library. The following
example has least order one. Use a fresh scratch directory in `work/`.

```sh
mkdir -p work
out=$(mktemp -d "$PWD/work/walk.XXXXXX")
src=experiments/walk-certificates
echo '{"patterns":[["A",["B","A"]],[["B","B"],"B"]]}' > "$out/input.json"
python3 "$src/solve.py" "$out/input.json" > "$out/evidence.json"
python3 "$src/check.py" "$out/input.json" "$out/evidence.json"
```

The checker prints `PASS zero` for all orders, `PASS one` for exactly
the positive orders and `PASS none` for no order. Rejection means the
evidence failed. A parser failure, timeout or other resource limit
leaves the question unanswered.

Accept either of the following kinds of JSON object.

* `{"patterns":[[L,R],...]}` gives simultaneous comparisons with one
  filling. A string is a shared name and a two-item array is an arrow.
  The pattern compiler reuses identical subexpressions.
* `{"n":2,"forks":[[0,1,1]],"asks":[[1,0]]}` gives a graph on vertices
  numbered from zero up to but excluding `n`. A fork gives the parent,
  left child and right child. A request gives the left and right vertex.
  Repetitions are allowed. The algorithm counts all vertices explicitly.

The `least` field is `zero`, `one` or `none`. Positive evidence (`zero`
and `one`) gives one row per vertex. Each row lists its representative,
offset, loose bit, rank, sign, potential and mask of incoming signs
(positive bit 1, negative bit 2). Offsets and potentials are canonical
signed hexadecimal strings as printed by Python's `hex`. The remaining
fields are integers. A sign of zero is allowed off cycles.

Negative evidence (`one` and `none`) gives a list `proof` of instructions
and a list `ends` of conclusion line numbers. References start at zero.
Each instruction is an array beginning with the rule name. The checker
recomputes endpoints, weights and strictness. For least one the conclusions
give two strict cycles of opposite signs with a strict path in between,
in that order. For impossibility they give a single strict zero cycle.

| Instruction | Meaning |
| --- | --- |
| `same x` | Identity at vertex x |
| `edge e` | Request at list index e |
| `child e s` | Descend fork e on side 1 or 2 |
| `rev i` | Reverse an earlier link |
| `add i j` | Join two earlier facts in order |
| `project i e f s` | Project link i through parent forks e and f on side s |

For very deep pattern trees Python's JSON decoder and recursive pattern
reader can hit recursion limits. Explicit graph inputs avoid deep syntax.
Arbitrary forged certificates can be much larger than the generated
ones. Use resource limits appropriate to the input.

## Check a concrete theorem

Use the pinned [bridge tools](../../bridge/README.md), including Lean
4.36.0. Run the following in the same shell with Elan on the path.

```sh
export LEAN_NUM_THREADS=1
python3 "$src/to_lean.py" "$out/input.json" "$out/evidence.json" > "$out/Example.lean"
(cd bridge && lake build TLCA12.WalkCertForms &&
  lake env lean -j1 -DwarningAsError=true "$out/Example.lean")
```

Inspect the generated literal input and statement. The conclusion for
a graph is about `graph.Solution`. Patterns give `Pairs.Solvable`,
the collected variable use when nonempty and the original variable use
for a singleton. The translator maps shared indices to first occurrences
in the Lean enumeration. The Python front end is unverified. Lean checks
the literal input and evidence by kernel reduction. Large terms may
exceed elaborator or kernel limits.

## Repeat the tests and audit

```sh
python3 "$src/test.py"
python3 "$src/audit.py" --receipt "$out/audit.json"
```

The first command runs the local tests alone. The second builds the
standalone import, checks the external pin, strictly elaborates each
`WalkCert*.lean`, reports the axioms of every public theorem declared
there and replays one export with leanchecker and Nanoda. It requires
the same tools as `bridge/check.py`. These scoped checks are separate
from the shared experiment manifest and historical bridge export.

For the optional independent comparison, make sure the pinned Git
object from [#305](https://github.com/mhenglein/TLCA-12-typability-hierarchy/pull/305)
is available locally. No checkout of that branch is needed.

```sh
pin=5c08f56125558d4cff5a9e28a8d253d1cbfe1822
git cat-file -e "$pin^{commit}" || git fetch --no-tags origin "$pin"
python3 "$src/reference.py" "$out/reference"
python3 "$src/test.py" --reference "$out/reference/compare.py" \
  --fixtures "$out/fixtures" > "$out/counts.json"
cmp "$out/counts.json" results/walk-certificates/counts.json
(cd bridge && for f in "$out"/fixtures/Proof*.lean
 do lake env lean -j1 -DwarningAsError=true "$f" || exit 1
 done)
```

The reference build extracts the 18 decision modules, Lean examples
and comparison script from the pinned object. It uses the local bridge
dependencies, compiles [Compare.lean](Compare.lean) and saves a separate
nine-root replay receipt at `$out/reference/receipt.json`.
`decideAt_correct` assumes a full enumeration. It works for **any**
optional Lean evidence, falling back to the pinned procedure on absence
or rejection. The comparison in `test.py` uses the pinned *Python*
elimination script after a SHA-256 check. Only the generated Lean
fixtures are concrete kernel tests of these Python outputs.
