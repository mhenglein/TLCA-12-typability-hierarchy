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

The clean source and receipt checks follow separately. The standalone
export is scoped to the new public theorem roots. The optional comparison
is scoped to #305's pinned decision dependencies and the four new
comparison theorems. The unmodified full historical formal suite and
paper build are outside this investigation.
