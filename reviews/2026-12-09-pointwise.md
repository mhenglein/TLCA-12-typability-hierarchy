# Review of the shared function and observer results

## Exact question

The TLCA problem asks whether every Fω-typable pure term has an F₁ typing of the same term. The assigned type and assumptions may change. The tests here concern a class of source functions, a specific failed declaration, and the output types a single source observer can produce. The original question remains open. [TLCA statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Repository conventions](../research/problem.md)

## Self-application and one observation

An independent reader built the source and boundary modules in a clean archive of `a7428cf` with Lean 4.33.1 (68 jobs). The then-current default library also built (86 jobs). In fresh Lean examples they inhabited S by the identity, checked the one-input derivation of self-application at S→S, instantiated the reduction to the looping term at widths 0 and 2, and applied the single-observation equivalence to a concrete body. They also tested open F₁ typing under one proper variable and the machine’s neutral lookup. [Reviewed commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/a7428cf)

The termination proof concerns head evaluation in well-formed F₁ contexts. A type denotes a collection of stacks that test a closure. A universal admits the union of the stacks from all its instances, so a realizing closure handles the stacks from every instance. The specific loop fails even this head-evaluation test. The conclusion excludes the proposed selector declaration at every arity. The very same term has a checked F₁ typing at U→U. [Head evaluation](../formal/FrontierResearch/Lowering/HeadNormalization.lean) · [Two inhabited controls](../formal/FrontierResearch/Lowering/PointwiseBoundary.lean)

## Two fixed inputs

The independent reader also built `ObserverPairs` from a separate archive of `dcb6790`. They tested the possible pair (X, X→X) and the impossible pair (X, X→(X→X)) in the proper context [X]. Their axiom queries for the two exact existence tests reported only `propext` and `Quot.sound`. Both directions concern precisely I and D, ordinary arrow outputs and a proper-only ambient context. The observer itself may use the full Fω constructor language. [Reviewed commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/dcb6790) · [Proof and decision procedure](../research/claims/C043.md)

## Source and target for a complete term

At `9b6d995`, the implementation of each of the two functions is checked at its jointly recovered source input and result patterns. At the first call the constructors merge; at the second they stay distinct. Each branch passes its computed result directly to the other function. Reading the checker statement shows that its only typing premises are the source kindings. The raw term and successful checker equations supply the other data. [Source reader](../formal/FrontierResearch/Lowering/PointwiseSource.lean) · [Selector proof](../formal/FrontierResearch/Lowering/PointwiseCarrier.lean) · [Complete program](../formal/FrontierResearch/Lowering/PointwiseCalls.lean)
