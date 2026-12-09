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

A fresh archive at [9b6d995](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/9b6d995) passed the independent targeted Lean build (62 jobs), the then-current library build (86 jobs), and the Python 3.12 infrastructure checks. The reader verified the two calls to `lower`, the differing producer checks, the result-only slot and the closed source and target judgments. They also constructed a different one-slot body λa.p (p a), inferred and typed it, and composed it with itself at two calls. They tested generalization at width zero. The selected theorems used only `propext` and `Quot.sound`.

The integrated source, target and two-input results at [c1affb8](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/c1affb8) passed the clean-clone reproduction with Lean 4.33.1. The fresh kernel replayed 597 audited declarations and the infrastructure passed 36 tests. There were no registered experiments.

## Finite input families

At [6898afc](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6898afc), the fixed-point test below cross-checked the production Lean decision procedure. Take all 22 ordinary trees on two variables with at most two arrows. For each three-input family, start from its two constant variable rows. Repeatedly add componentwise arrows and applications of the formal input, retaining rows within the bound, until the set stops growing. Every componentwise arrow and every monomorphic tree application retains its input as a subtree, so this finite enumeration covers all derivable rows within the bound. Compare this set with the answers returned by `ObserverFamily.accepts` on all 22³ tuples. The identifier T here denotes λX.X→(X→X).

| Input family | Tuples checked | Accepted by both methods |
|---|---:|---:|
| I, D, T | 10,648 | 24 |
| I, I, D | 10,648 | 32 |
| I, I, I | 10,648 | 22 |
| D, D, I | 10,648 | 32 |

The bounded cross-check agreed on all 42,592 tuples. The general claim follows separately from `ObserverFamily.accepts_iff_observer`. The clean-code controls also cover the empty family and convertible coordinates. [Formal theorem and controls](../formal/FrontierResearch/Lowering/ObserverFamily.lean)

A second independent reader built clean archives of `dcb6790` and `6898afc` with Lean 4.33.1. For two inputs they wrote an observer λG.G (X→Y), tested an impossible pair with different inner branches, and checked a constructor redex that discards an internal universal. For the finite extension they replayed the 32-job module build and 95-job library, exercised the raw-input existence theorem, the empty family, and a change in a non-first coordinate on identity-only and unequal inputs. The inventory at that feature commit still held 597 entries. The integrator then reproduced [39f7dfd](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/39f7dfd) with Python 3.12.5 and a fresh kernel. All 613 audited declarations and 36 infrastructure tests passed.

## Fixed variable and arbitrary consumers

At [8bb8e75](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/8bb8e75), fresh Lean examples checked an index-two lookup in a higher-kind context and a consumer λf.f p that passes the original argument under another lambda. After changing just p's declaration from S to W, the consumer retains its result (S→W)→W. The test also instantiated a variable at W with S in both positions and recovered a typing of K at S from its typing at W. Lean reports only `propext` and `Quot.sound` for the general lookup obstruction, specialization, consumer theorem and underlying assumption-replacement rule. [Proof and both inhabited controls](../formal/FrontierResearch/Lowering/ObserverVariable.lean)

An independent reader replayed the same revision in a clean archive with Lean 4.33.1. The target module built in 66 jobs, the full library in 96, and a separate probe module in 67. The reader checked the negative result at indices 0, 1 and 2, including a high-kind context. They checked a consumer under another lambda, a change from [S,S] to [W,S], an actual high instantiation, and detours through generalization, elimination and conversion. All three public theorems reported only `propext` and `Quot.sound`. The then-current audit listed 613 prior entries. The reader's default Python was 3.9.6. The integrator ran the infrastructure checks using the supported Python 3.12.5 and all 36 tests passed.
