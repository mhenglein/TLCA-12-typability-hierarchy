# TLCA 12 · The Fω typability hierarchy

**Does every Fω-typable pure λ-term have an F₁ typing? Yes.** [Xuyang Peng](https://hexagonmath.org/pdf/2612.01358v1) proved this for open and closed terms. The term stays unchanged, including its redexes. The assumptions and result type can change. Peng also proved that requiring an endomorphism type `A → A` can force any positive constructor order.

**[Read the main PDF](output/pdf/why-higher-order-types-can-disappear.pdf)** · [Editable LaTeX](paper/why-higher-order-types-can-disappear.tex) · [All LaTeX sources (ZIP)](output/latex/tlca12-sources.zip) · [Lean proof](bridge/TLCA12.lean) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Independent review](reviews/2026-12-12-companion.md)

**[Exponential compression of shared type constraints](output/pdf/parameter-compression.pdf)** · [LaTeX](paper/parameter-compression.tex) · [Lean](bridge/TLCA12/ParameterTogether.lean#L39) · [Review and checks](reviews/2026-12-15-parameters.md)

For one variable, prescribe two shared arrow patterns with 2n+1 arrows, n > 0. The [minimum number of free parameters](output/pdf/parameter-width.pdf) is 2^n at orders zero and one. At order two it drops to one. The size of a written certificate depends on the permitted substitutions.

- **Identity on the right.** The [exact minimum](output/pdf/parameter-size.pdf) through order two is 10·2^n+5−n symbols. Every optimum uses 2^n ground parameters. At order three the minimum is quadratic.
- **Two commuting substitutions.** [Order two suffices for polynomial cost](output/pdf/parameter-actions.pdf). One parameter taking n+2 binary selectors [gives both savings at once](output/pdf/parameter-packing.pdf). The optimal growth rate remains open.

These bounds charge the kind context, both substitutions, all fillings and the unshared proof before normalization. Additional results cover [bounded arity](output/pdf/parameter-arity.pdf) and [limits on the use of order three](output/pdf/parameter-reuse.pdf).

**Interim results · 14 December 2026.** [Finite walk certificates](notes/2026-12-14-walk-certificates.md) distinguish order zero, order one and impossibility for the shared arrow patterns. [Lean checks the certificates](bridge/TLCA12/WalkCert.lean). The algorithm and its running time have a separate [review](reviews/2026-12-14-walk-certificates.md).

[Cumulative bounds on a ray](bridge/TLCA12/WalkCertGrowth.lean) transfer solutions at the same constructor order when the excess demand has a constant upper bound. [The network theorem](bridge/TLCA12/WalkCertBranch.lean) applies to levelled networks admitting the stated potential and covering ray. A general criterion for infinite graphs remains open.

## What does higher order add?

It can preserve relationships between types and shorten proofs. The following results build on [Peng’s Lean development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00).

- **Shared arrow patterns.** For any finite list of comparisons with one commuting substitution on each side, [two conditions on walks](research/claims/C330.md) determine the least order. A zero-weight return through an arrow rules out every order. Otherwise System F suffices exactly when no return can reach one of opposite sign. Order one handles all other cases. [Four visible arrows and two names](research/claims/C333.md) are sharp for one variable use. [Paper](output/pdf/shared-patterns.pdf) · [LaTeX](paper/shared-patterns.tex) · [Lean](bridge/TLCA12/PatternCriterion.lean)
- **Decision procedure.** A [verified test](bridge/TLCA12/DecisionForms.lean#L57) decides whether shared patterns need order zero, need order one or have no solution. It computes [exact thresholds](research/claims/C335.md) for arbitrarily long walks. Lean proves a [magnitude bound](research/claims/C336.md) on finite weights. The paper derives polynomial time for explicit inputs with polynomial-time equality. [PDF](output/pdf/finite-shifts.pdf) · [LaTeX](paper/finite-shifts.tex) · [Examples](experiments/finite-shifts/Examples.lean)
- **System F.** If one commuting pair of substitutions compares all outputs with their inputs, [a receiving substitution alone suffices](research/claims/C326.md). Bind just one of two new sets of parameters. This works on arbitrary networks, including infinite ones. [At most two normal labellings](research/claims/C327.md) detect every failed implication between uniform word pairs. Positive orders remain open. [Paper](output/pdf/disjoint-actions.pdf) · [LaTeX](paper/disjoint-actions.tex) · [Lean](bridge/TLCA12/SpanTestZero.lean)
- **Shared substitutions.** Derive the inputs and result from one type by sequences of substitutions. [A prefix test](research/claims/C268.md) tells exactly when every program can descend to order one. Otherwise even β-normal programs can require every positive order. The same test [classifies finite closed type assignments](research/claims/C269.md).
- **Composition.** With substitutions at both ends of a link, a [finite prefix test](research/claims/C281.md) decides when all programs can use ordinary shared types at the same order, [even on cycles](research/claims/C280.md). Failure gives a β-normal example that passes the local equations in System F but has no ordinary solution in Fω. [Lowering arbitrary source orders](research/claims/C279.md) to one fixed positive order also requires acyclicity. [Receiving substitutions alone](research/claims/C275.md) give a simpler path test.
- **Uniform comparisons.** On finite networks with [one common word pair](research/claims/C288.md) and the variable tests retained, all solutions descend to order one exactly when the graph is acyclic or the words have no common right extension. Otherwise a [closed walk that runs twice](research/claims/C285.md) forces every positive least order. [Paper](output/pdf/one-slot.pdf) · [Lean](bridge/TLCA12/AdapterCriterion.lean)
- **At a fixed order.** Any common pair gives [at most four conditions](research/claims/C300.md), even on infinite networks. [Two nodes per term](research/claims/C303.md) are optimal for separating ordinary sharing from a receiving substitution. A [single normal labelling](research/claims/C302.md) detects feasible two-step walks when there are finitely many receiving words. [Paper](output/pdf/word-pairs.pdf) · [Lean](bridge/TLCA12/PairShapeExact.lean)
- **Infinite networks.** Assume finitely many receiving words. If each output depends on only finitely many places where terms use two distinct suppliers, [two tests characterize ordinary sharing](research/claims/C320.md) at the same order. Incoming walks must agree in pairs. Along each infinite backward walk making consistent choices, no letter can have unbounded net gain. [An infinite comb](research/claims/C321.md) passes both tests without a schedule. [Paper](output/pdf/backward-walks.pdf) · [Lean](bridge/TLCA12/RayTestSparse.lean)
- **Which outputs must stabilize?** In a commuting solution, iterate the receiving substitution and close the type parameters. On finite graphs, requiring these schemes to stabilize on a chosen set guarantees ordinary sharing for all labellings [exactly when the set meets every cycle](research/claims/C313.md). [A separate criterion](research/claims/C316.md) removes just the supplier substitution. [Paper](output/pdf/iterated-types.pdf) · [Lean](bridge/TLCA12/PairSplitBoundary.lean)
- **What walks tell us.** [One normal program](research/claims/C305.md) tests any finite family of nonempty walks with finite receiving range. If each vertex has bounded incoming lengths and at most one distinct port, ordinary sharing works for every labelling exactly when every walk can run. [These conditions are sharp](research/claims/C308.md). [Paper](output/pdf/walk-tests.pdf) · [Lean](bridge/TLCA12/WalkTestBoundary.lean)
- **When do pairs suffice?** [Two walks](research/claims/C309.md) test whether their possible final words overlap. With finite receiving range, [pairwise agreement characterizes ordinary sharing](research/claims/C311.md) if the shortest possible endings are bounded at each vertex. [This works for all assignments](research/claims/C312.md) exactly on wirings with bounded incoming lengths at each vertex, allowing arbitrary branching. [Paper](output/pdf/walk-pairs.pdf) · [Lean](bridge/TLCA12/CrossTestSharing.lean)
- **Different comparisons.** [Feasible walks of every length](research/claims/C289.md) force every positive least order on β-normal programs. A [12-vertex example](research/claims/C291.md) does this although **no nonempty closed walk runs twice**. A [given walk can be tested](research/claims/C282.md). [No algorithm decides whether one exists](research/claims/C290.md), by a reduction from the periodic-orbit problem of Cassaigne, Ollinger and Torres-Avilés. [Paper](output/pdf/aperiodic.pdf) · [Lean](bridge/TLCA12/AperiodicExample.lean)
- **When bounded walks suffice.** Suppose distinct words have no common right extension. Even when many programs share one input, [every solvable labelling descends](research/claims/C293.md) exactly when the graph of vertex and word pairs is acyclic. This is equivalent to bounded feasible length. With [one receiving vertex per port](research/claims/C292.md), one ordinary term also suffices. [Paper](output/pdf/shared-ports.pdf) · [Lean](bridge/TLCA12/FacesCriterion.lean)
- **Overlapping words.** Give compatible words the same color wherever they act on declarations with a common tag. If [a prefix schedule](research/claims/C294.md) exists on vertex and color pairs, [bounded walks characterize descent](research/claims/C295.md). A [three-port example](research/claims/C296.md) shows that descent can hold without any such schedule. [Paper](output/pdf/overlapping-words.pdf) · [Lean](bridge/TLCA12/LiftSiteLocal.lean)
- **Individual programs.** Under the same schedule and color conditions, replacing words by single letters preserves [every positive typing order](research/claims/C297.md) of each labelling, even on cycles. [Sending and receiving suffixes](research/claims/C299.md) can behave very differently. [Paper](output/pdf/positive-orders.pdf) · [Lean](bridge/TLCA12/SpectrumCriterion.lean)
- **Exact types.** [Atomic assumptions](bridge/TLCA12/Atomic.lean) can all stay fixed. So can an atomic result. This settles the [single-use projection question](bridge/TLCA12/Selected.lean).
- **Shared declarations.** With one producer per vertex, every solvable [finite network](research/claims/C262.md) descends exactly when it has no directed cycle. [Prescribed arrow shapes](research/claims/C263.md) can break cycles.
- **Small examples.** [Thirteen syntax nodes](research/claims/C277.md) suffice for an endomorphism at order one that System F cannot type as an endomorphism. [At least eight](research/claims/C278.md) are necessary for closed normal terms. [Shorter witnesses](research/claims/C276.md) also separate every higher pair of adjacent orders.
- **Proof size.** At fixed orders s > r ≥ 1, [linear proofs with sharing](research/claims/C267.md) at s can require a tower of s−r exponentials at r. [Explicit trees](research/claims/C264.md) and [normalized type heights](research/claims/C265.md) have separate bounds.

**Open.** Can a term family that branches infinitely often [on the comb](research/claims/C321.md) separate the two typings? At positive order, can a [commuting pair](research/claims/C300.md) admit more programs than a receiving substitution alone? When distinct words overlap but feasible walks have bounded length, can we always lower order while [keeping the variable tests](research/claims/C289.md) at both ends? Arbitrary type equations, literal unpadded simple arrows, repeated projection calls and minimum witness sizes remain open. [Research status](STATE.md)

## Papers and editable sources

| Reading copy | Editable LaTeX | Lean replay |
| --- | --- | --- |
| [Why higher-order types can disappear](output/pdf/why-higher-order-types-can-disappear.pdf) | [Source](paper/why-higher-order-types-can-disappear.tex) | `--consequences` |
| [Which substitution paths preserve typability?](output/pdf/substitution-paths.pdf) | [Source](paper/substitution-paths.tex) | `--schemes` |
| [When do separate type checks compose?](output/pdf/substitution-networks.pdf) | [Source](paper/substitution-networks.tex) | `--offsets` |
| [When do substitutions on both sides preserve sharing?](output/pdf/two-sided-substitutions.pdf) | [Source](paper/two-sided-substitutions.tex) | `--offsets` |
| [Exponential compression of shared type constraints](output/pdf/parameter-compression.pdf) | [Source](paper/parameter-compression.tex) | `--offsets` |
| [How many free type parameters does a shared judgement need?](output/pdf/parameter-width.pdf) | [Source](paper/parameter-width.tex) | `--offsets` |
| [A strict order hierarchy for one free type parameter](output/pdf/parameter-arity.pdf) | [Source](paper/parameter-arity.tex) | `--offsets` |
| [The written cost of a shared type judgement at orders two and three](output/pdf/parameter-size.pdf) | [Source](paper/parameter-size.tex) | `--offsets` |
| [How often must order three be used?](output/pdf/parameter-reuse.pdf) | [Source](paper/parameter-reuse.tex) | `--offsets` |
| [A second substitution saves one order in the size of type certificates](output/pdf/parameter-actions.pdf) | [Source](paper/parameter-actions.tex) | `--offsets` |
| [What can a proper type observe?](output/pdf/parameter-packing.pdf) | [Source](paper/parameter-packing.tex) | `--offsets` |
| [Deciding the least constructor order for shared arrow patterns](output/pdf/finite-shifts.pdf) | [Source](paper/finite-shifts.tex) | `--offsets` |
| [When shared arrow patterns need higher-order polymorphism](output/pdf/shared-patterns.pdf) | [Source](paper/shared-patterns.tex) | `--offsets` |
| [Separating commuting substitutions in System F](output/pdf/disjoint-actions.pdf) | [Source](paper/disjoint-actions.tex) | `--offsets` |
| [Ordinary sharing on infinite networks of polymorphic terms](output/pdf/backward-walks.pdf) | [Source](paper/backward-walks.tex) | `--offsets` |
| [When can a polymorphic typing dispense with substitution?](output/pdf/iterated-types.pdf) | [Source](paper/iterated-types.tex) | `--offsets` |
| [Pairs of walks and ordinary sharing in polymorphic type assignment](output/pdf/walk-pairs.pdf) | [Source](paper/walk-pairs.tex) | `--offsets` |
| [When do individual walks suffice for polymorphic type sharing?](output/pdf/walk-tests.pdf) | [Source](paper/walk-tests.tex) | `--offsets` |
| [Which substitution words matter in polymorphic type assignment?](output/pdf/word-pairs.pdf) | [Source](paper/word-pairs.tex) | `--offsets` |
| [Preserving each positive order in polymorphic type assignment](output/pdf/positive-orders.pdf) | [Source](paper/positive-orders.tex) | `--offsets` |
| [Overlapping substitution words in polymorphic type assignment](output/pdf/overlapping-words.pdf) | [Source](paper/overlapping-words.tex) | `--offsets` |
| [Bounded walks and shared inputs in polymorphic type assignment](output/pdf/shared-ports.pdf) | [Source](paper/shared-ports.tex) | `--offsets` |
| [Bounded walks and polymorphic type assignment with separated substitution words](output/pdf/separated-words.pdf) | [Source](paper/separated-words.tex) | `--offsets` |
| [High constructor order without a repeatable circuit](output/pdf/aperiodic.pdf) | [Source](paper/aperiodic.tex) | `--offsets` |
| [Long walks force high constructor order](output/pdf/long-walks.pdf) | [Source](paper/long-walks.tex) | `--offsets` |
| [When does a shared type comparison preserve the order hierarchy?](output/pdf/one-slot.pdf) | [Source](paper/one-slot.tex) | `--offsets` |
| [Finite copies and closed walks in polymorphic type assignment](output/pdf/finite-copies.pdf) | [Source](paper/finite-copies.tex) | `--offsets` |
| [Two traversals suffice for repeatable feedback in polymorphic typing](output/pdf/repeatable-circuits.pdf) | [Source](paper/repeatable-circuits.tex) | `--offsets` |
| [Which type names can stay fixed?](output/pdf/keeping-type-names.pdf) | [Source](paper/keeping-type-names.tex) | `--colors`, `--atomic` |
| [When types feed back](output/pdf/when-types-feed-back.pdf) | [Source](paper/when-types-feed-back.tex) | `--networks` |
| [Where an arrow shape breaks a cycle](output/pdf/arrow-shapes.pdf) | [Source](paper/arrow-shapes.tex) | `--interfaces` |
| [The cost of lowering constructor order](output/pdf/the-cost-of-lowering-order.pdf) | [Source](paper/the-cost-of-lowering-order.tex) | `--cost`, `--height` |
| [How much can sharing save?](output/pdf/sharing-proofs.pdf) | [Source](paper/sharing-proofs.tex) | `--shared` |
| [Short normal witnesses for the endomorphism hierarchy](output/pdf/small-endomorphisms.pdf) | [Source](paper/small-endomorphisms.tex) | `--small` |

## Verify the answer

Use Git, Python 3.12 and the [pinned Lean 4.36.0 toolchain](bridge/README.md). The first command checks collapse. The second audits the full set of results and runs Lean and Nanoda on a fresh export.

```sh
python3 bridge/check.py --theorem
python3 bridge/check.py --consequences
```

With the [paper dependencies](paper/README.md) installed, run `python3 paper/build.py` to build the PDFs and source ZIP. Add `--check` for a byte comparison. [Edition and independent review](reviews/2026-12-13-journal.md) · [Reproduction protocol](docs/reproduction.md) · [Proof runs](https://github.com/mhenglein/TLCA-12-typability-hierarchy/actions/workflows/bridge.yml)

## What is proved here?

Our [independent investigation](HISTORY.md) led to the companion examples. We subsequently [checked Peng’s results against the original local definitions](research/claims/C258.md). The extensions use his intrinsic Curry system. The [atomic results](bridge/TLCA12/Selected.lean) also return to the original rules.

[Research index](research/INDEX.md) · [Earlier questions](research/closeout.md) · [Literature](sources/literature.md) · [BibTeX](sources/references.bib) · [Checksums](sources/checksums.md) · [Contributing](CONTRIBUTING.md) · [Original project template](https://github.com/mhenglein/frontier-research-template)
