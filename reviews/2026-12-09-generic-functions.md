# Shared generic functions and finite selectors

## Review scope

The source question asks for some F₁ typing of the identical pure term. A failure at one prescribed type needs a separate retest with a different function declaration. C033–C035 concern the source checker, an empty translated arrow, and a finite representation theorem. The formal development uses the curried type-assignment rules in this repository. [Problem and conventions](../research/problem.md) · [Issue 33](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/33) · [Issue 34](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/34)

The source and target checks are separate Lean theorems. The first compares the returned description with the raw source type using constructor conversion. The second checks the raw term in F₁. The closed control supplies the function, argument and continuation. The negative control rules out every closed term at the computed arrow and then exhibits an alternate F₁ typing of the original subject. [Source agreement](../formal/FrontierResearch/Lowering/GenericTraceSource.lean) · [Raw examples](../formal/FrontierResearch/Lowering/GenericTraceExamples.lean) · [Empty arrow](../formal/FrontierResearch/Lowering/GenericTraceBoundary.lean)

## Independent reading of the checker

A reviewer built the five checker, agreement and boundary modules in a clean archive of `f5ff320` with Lean 4.33.1 (58 jobs). They instantiated both closed theorems at depths 1 and 2, checked that the two raw spines differ, and reconstructed the empty-arrow proof by applying its hypothetical inhabitant to a polymorphic identity. A fresh kernel accepted the probe. Their axiom queries on the selected statements reported only `propext` and `Quot.sound`. They checked that success implies source agreement in the direction required and distinguished a failed type choice from untypability. The full audit at the reviewed commit still contained the previous inventory. The new declarations are added in integration. [Reviewed checker commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f5ff320)

In a second clean archive at `ed8f3db`, the same reader built the direct carrier theorem and its example (48 jobs). They verified that the same term indices refer to f and p at both applications. The parameter in this direct theorem has kind ★. Each high constructor can be chosen independently at the two uses. [Reviewed direct theorem](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ed8f3db)
