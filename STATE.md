# Current research state

**TLCA #12 is settled.** Xuyang Peng proved collapse and separation. Start with the [companion paper](output/pdf/why-higher-order-types-can-disappear.pdf), [original question](research/problem.md) and [local verification](bridge/README.md). The source rule definitions and the approved problem statement are unchanged.

## Publication

Every current paper and subsequent update requires editable LaTeX, its matching PDF, a reproducible build and direct links in the README. Keep working papers explicit about proof coverage, prior work and open problems. Check the public files on the default branch before recording publication. [Publication standard](AGENTS.md#publication-standard) · [Standalone source archive](output/latex/tlca12-sources.zip) · [Edition review](reviews/2026-12-13-journal.md) · [#264](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/264)

## Beyond the collapse

**[Two-sided substitutions](output/pdf/two-sided-substitutions.pdf).** [C279](research/claims/C279.md) characterizes descent to ordinary sharing for arbitrary producing and receiving words. On an acyclic graph the projected prefix test preserves every order, including zero, or one normal example passes the literal tests at every order and has no ordinary solution in Fω. Even a chain can fail. The general question of lowering order while retaining the substituted tests stays open. [Lean](bridge/TLCA12/Dual.lean) · [Review](reviews/2026-12-13-two-sided.md) · [#260](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/260)

**[Composition and shared substitutions](output/pdf/substitution-networks.pdf).** [C272](research/claims/C272.md) gives an exact criterion for plugging together independently typed programs on a finite tree. A single incompatible pair permits an untypable loop. [C273](research/claims/C273.md) proves an acyclicity criterion and strict hierarchy under commutation assumptions when input and output types can move by different substitutions. [C274](research/claims/C274.md) characterizes schedules when only the receiving types move. [C275](research/claims/C275.md) proves necessity even when paths rejoin, and characterizes descent on all finite graphs when only receiving types move. See the section on exact descent with receiving substitutions. [First review](reviews/2026-12-13-substitution-networks.md) · [Converse review](reviews/2026-12-13-rejoining.md) · [#262](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/262) · [#260](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/260)

**[C262](research/claims/C262.md) and [C263](research/claims/C263.md) are proved and reviewed.** Every solvable labelling of a finite system with one declaration per producer descends to order one iff the graph is acyclic. With partially prescribed arrow shapes and possible external declarations, the exact condition is that every cycle meets a mark. A missed cycle can force every positive order. [Sharing paper](output/pdf/when-types-feed-back.pdf) · [Shape paper](output/pdf/arrow-shapes.pdf) · [Independent checks](reviews/2026-12-13-networks.md) · [#248](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/248) · [#249](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/249)

**[C264](research/claims/C264.md) and [C265](research/claims/C265.md) are proved and reviewed.** [Explicit proof trees](bridge/TLCA12/Cost.lean) exhibit a tower lower bound at every fixed pair of positive orders. [Normalized judgment heights](bridge/TLCA12/Tower.lean) give a different tower bound when the target is order one. Both passed scoped dependency audits and Lean and Nanoda replays. [Paper](output/pdf/the-cost-of-lowering-order.pdf) · [#254](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/254) · [#251](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/251)

[Independent checks](reviews/2026-12-13-cost.md) cover unshared cost and normalized height. **[C266](research/claims/C266.md) and [C267](research/claims/C267.md) are proved and reviewed.** The [literal ground assignments](output/pdf/keeping-type-names.pdf) result preserves all prescribed names. [Sharing syntax and proof steps](output/pdf/sharing-proofs.pdf) permits optimal linear source proofs while all lower positive orders still incur a tower. [Review and replay evidence](reviews/2026-12-13-names-and-sharing.md)

**[Substitution paths](output/pdf/substitution-paths.pdf).** [C268](research/claims/C268.md) classifies single judgments where an unknown type supplies all inputs and the output through words of shared substitutions. Incompatible paths allow ordinary typability at the same order. One compatible input can force any positive least order on normal terms. [C269](research/claims/C269.md) gives the simultaneous closed-type criterion. [C270](research/claims/C270.md) compiles independent instance demands to one endomorphism. [Review and limitations](reviews/2026-12-13-paths.md) · [#255](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/255)

**[C271](research/claims/C271.md) is proved and reviewed.** Keep all atomic declarations literally. An atomic result can stay fixed too. In the original Curry rules this solves [#56](research/questions/Q056.md) and [#52](research/questions/Q052.md), including exact W → W for normal non-erasing operators using the argument once. [Paper, atomic consequences](output/pdf/keeping-type-names.pdf) · [Independent review](reviews/2026-12-13-atomic.md) · [Repeated uses remain open](research/questions/Q232.md)

**[Small normal witnesses](output/pdf/small-endomorphisms.pdf).** [C276](research/claims/C276.md) shortens Peng’s family to 8j + 18 nodes for j ≥ 1. [C277](research/claims/C277.md) separates order zero and one with 13 nodes. [C278](research/claims/C278.md) rules out every closed normal term below eight nodes. Smaller candidates for the first jump can only have 8–12 nodes in this class. [Lean](bridge/TLCA12/SmallCheck.lean) · [Review](reviews/2026-12-13-short-witnesses.md) · [#250](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/250)

**Current investigations.** [#250](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/250) seeks minimal witnesses. [#249](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/249) includes exact unpadded arrows and multiple producers. [#251](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/251) retains open bounds for normalized judgment height. [#252](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/252) and [#253](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/253) track a shorter proof and comparisons with the other TLCA problems.

The extensions use Xuyang Peng’s pinned intrinsic syntax. C271 also returns to the original raw rules. Priority beyond the cited comparisons is unverified. See the [branch and issue review](reviews/2026-12-13-reconciliation.md) and [integration log](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/258).

## Checked results

- [C258](research/claims/C258.md) and [C002](research/claims/C002.md) give the two directions for every pure term. [C259](research/claims/C259.md) checks the saturated and curried presentations. [Independent comparison review](reviews/2026-12-12-collapse-bridge.md)
- [C260](research/claims/C260.md) checks Peng’s first separation above order one. The witness has an Fω endomorphism type, some F₁ type and no F₁ endomorphism type. [Companion review](reviews/2026-12-12-companion.md)
- [C261](research/claims/C261.md) gives positive answers to #121, #132 and #162. [noCritical](bridge/TLCA12/Consequences.lean) rules out the premise of #116. It also follows from collapse that the two declarations in [Q224](research/questions/Q224.md) exist and the last argument in [C246](research/claims/C246.md) can be supplied.
- [Q007](research/questions/Q007.md) has a positive answer. [Q005](research/questions/Q005.md) and [Q178](research/questions/Q178.md) have negative answers.

## Where to contribute

[The issue review](research/closeout.md) classifies all 30 pre-release questions. The 24 remaining investigations ask for a particular construction, stronger assumptions on the result, a conclusion without an Fω premise, or a source audit. None blocks #12. [Q004](research/questions/Q004.md) asks about finite specialization and [Q008](research/questions/Q008.md) is deferred.

Work on the main question is complete. Before taking any side question, check its latest issue comments for file ownership and follow the [contribution guide](CONTRIBUTING.md). The [research registry](research/registry.json) records the current statuses. [Earlier search](HISTORY.md) · [Index](research/INDEX.md)

## Checking the evidence

The [proof replay](bridge/README.md) uses Lean 4.36.0. The earlier [formal library](formal/README.md) uses Lean 4.33.1. The [reproduction protocol](docs/reproduction.md) distinguishes both checks from historical experiments. A source search, bounded experiment or earlier attempt is evidence only for its stated scope.
