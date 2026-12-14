# Review of walk certificates and infinite families

14 December 2026 · local investigation [#306](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/306)
· base `6517d59a41fcc56c4935db0b30eda6e0943d6ad2`

Read [the proofs](../notes/2026-12-14-walk-certificates.md) and
[replay instructions](../experiments/walk-certificates/README.md).
This is a scoped working record. Integration into the registry, the
shared bridge import, the experiment manifest and the main README is
deferred under the live [#302](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/302)
claim. No paper changes or publication.

## Readback and independent review

The writer read back the imported hypotheses in C330 and C331, the
finite checker, the simultaneous typing statements and the pinned
proof dependencies. Three independent Codex reviewers worked read-only.
This is internal review. It carries no external endorsement.

* The finite reviewer compared the producer, independent Python replay,
  size estimates, doubling examples and optional Lean comparison.
  The decisive checks are propagation only after joining, preserving
  the child offset when a second fork is discarded, requiring a strict
  join between opposed returns and retaining the full-enumeration
  hypothesis on the fallback. No mathematical gap was found. We added
  the disjoint-pair argument for offset width and spelled out the
  last self-request cancellation.
* A second reviewer read the local invariants, replay and pattern
  translation, then independently compared the infinite arguments with
  the Lean statements. This included the independent power grid, zero
  block lengths, the kind of the squaring parameter, the graded case and
  the same filling across all tests. The closed solution of arbitrarily
  many simultaneous exposed two-arrow tests follows by reusing the
  explicit witness of `two_exposed` in each test. Bounded incidence is
  read directly from the graph definition.
* A proof reviewer checked both directions of the graph and judgement
  reductions, the growth obstruction and construction, the ternary
  probe, the all-orders reduction and prefix cancellation. The
  second-order four-place relation and effective coding argument also
  received independent review as ordinary proofs. A further readback
  covered the subsequent Lean proof of the second-order estimate in
  WalkCertFamily, Quad, Profiles, Cost and Two. It confirmed that
  the context order alone bounds the exponential growth, with no final
  substitution, and that the double-exponential family has least order
  three. No proof blocker was found.
* Two reviewers checked the branching extension separately. Readback
  confirmed the trace comparison at merges, including zero lengths,
  the maximum **through** a level, covering dead ends and empty
  levels, and the single residual chosen at a merge. The second
  check confirmed that each directed path from any starting vertex
  can have its own order-zero witnesses and that the tree preserves
  all global orders. The coding claim concerns primitive-recursive
  syntax. The finite-fragment converse is an ordinary deduction from
  finitary derivations. The example uses duplicate-child forks in the
  expanded graph and unit level increments in the original network.

## Repairs and controls

A projection plus a positive offset need not preserve every binary
bound against an arbitrary different function. The first-order proof
uses a ternary relation to show actual stability before estimating
increments. The second-order argument fixes projection offsets across
the four inputs before comparing costs. Both estimates concern
iteration **without** a final substitution. Neither strengthens Peng's
bound for an observation with an extra final action.

The Python checker now rejects negative ranks, non-integral indices,
duplicate JSON keys and malformed proof references. Signed hex avoids
the interpreter's decimal conversion limit on large offsets. Strict
zipping and a first-occurrence map handle duplicate subexpressions
between the two enumerations. Deep JSON and concrete kernel resource
limits remain practical limitations. The reference build requires a
fresh directory. The first two scratch builds failed through module
shadowing and then a missing root object. Isolating the Lake search
path and linking the unchanged base library fixed both. A preliminary
nine-root replay passed in a dirty tree. It was development evidence
only.

## Verification

The following runs use clean source
`19d90e7d307d8733268b1d7e06bb9aad5ddb689f`, including the initial finite
and chain result `334c7ba` and the second-order bound `c14f9c9`. Later
receipt and documentation changes are outside the audited source.
Commands are given in the [experiment README](../experiments/walk-certificates/README.md).
Python was 3.12.4 and Lean was 4.36.0 for arm64 macOS, with one Lean
worker. The upstream Fω proof was clean at
`2225cccf2680b0c17fd527a4fefc0938a7318b00`. The optional reference
was the Git object `5c08f56125558d4cff5a9e28a8d253d1cbfe1822` from
[#305](https://github.com/mhenglein/TLCA-12-typability-hierarchy/pull/305).

| Check | Outcome and scope |
| --- | --- |
| Standalone import and strict elaboration | PASS for 28 files. One inherited Lake warning on deprecated `dif_pos` at `formal/FrontierResearch/Lowering/Inhabitation.lean` line 374. No warning in the new sources. |
| [Axioms and export](../results/walk-certificates/audit.json) | PASS for 217 public theorem roots. Lean's checker and Nanoda accepted one export with 3,945 declarations. |
| [Optional comparison](../results/walk-certificates/comparison.json) | PASS for 18 pinned decision modules, their examples and the combined procedure. Both checkers accepted a separate nine-root export with 3,951 declarations. |
| [Independent finite comparison](../results/walk-certificates/counts.json) | PASS for all 9,784 inputs below. |
| Concrete translation | PASS for all 18 generated Lean files and the README example, using `decide +kernel` on the evidence. The generated inputs and evidence were read back and the sources regenerated byte for byte. |
| Negative and width controls | PASS for 171 rejected mutations and five sizes of the doubling family. At 512 stages the largest offset used 513 bits and the shared refutation used 7,188 instructions. |
| Clean reproduction | PASS for `python3 scripts/reproduce.py --output <fresh-directory>`. This runs the repository checks including 39 tooling tests and the registered E001 experiment. Scoped checks above ran separately. |
| Full historical formal suite and paper build | NOT RUN. No publication, integration or modification to these shared paths. |

Both export checks enforce the existing policy allowing only
`propext`, `Classical.choice` and `Quot.sound`. Their dependencies
overlap. The declaration counts must not be added together. The
[run summary](../results/walk-certificates/run.json) records source
hashes, the concrete test set digest and scope. The clean reproduction
used a temporary source copy in ignored scratch space with a sibling
output directory, satisfying the script's separate-output condition.

### Bounded comparisons

The reference comparator is the Python elimination script from the
pinned PR. All finite results also passed independent local checking.
The graph library shares input reading with the producer. These counts
are empirical controls on the ordinary algorithm proof.

| Corpus | Zero | One | Impossible |
| --- | ---: | ---: | ---: |
| All subsets of eight forks and four requests on two vertices | 28 | 0 | 4,068 |
| All ordered single pairs with four arrows in total over two names | 2,360 | 16 | 312 |
| Random explicit graphs on one to ten vertices, seed 1214 | 863 | 0 | 2,137 |

### What the formal results say

* [Soundness](../bridge/TLCA12/WalkCertCheck.lean) assumes all vertices
  occur in a finite enumeration. The concrete version uses Fin.
  [Pattern results](../bridge/TLCA12/WalkCertForms.lean) include shared
  lists, single variable uses and collection for a nonempty list.
  [Compare](../experiments/walk-certificates/Compare.lean) proves the
  decision with a total fallback for any optional evidence.
* [Infinite criteria](../bridge/TLCA12/WalkCertBranch.lean) apply to
  rooted levelled duplication constraints. The envelope preserves the
  order exactly. [Separate paths](../bridge/TLCA12/WalkCertSpurs.lean)
  can all have order zero while the joint tests have no solution.
  [Three-arrow tests](../bridge/TLCA12/WalkCertEncode.lean) use one
  filling across the family, with both roots exposed. They are tests
  of an actual variable in Peng's ranked rules.
* The Python producer, parsing and translation, time and bit bounds,
  certificate lower bounds, and effective coding for the arithmetical
  hierarchy are outside the Lean export. The proofs of the underlying
  criteria and uniform reductions are inside it. Recovery of ordinary
  sharing for arbitrary labellings in #295 remains open. The extension
  here uses fixed patterns.
* **Open.** Does a context of order $r\ge3$ bound the spine value of
  an iterated type with no final substitution by a tower of height
  $r-1$ on a linear input? The four-place proof currently treats only
  first-order arguments to the parameters. A proof or a counterexample
  would sharpen the numerical threshold question. The all-orders
  existence theorem and the exact reduction to a ray are independent
  of this open question.
