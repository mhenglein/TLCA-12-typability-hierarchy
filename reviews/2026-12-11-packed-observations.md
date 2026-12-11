# Independent review of the packed observation bound and its callers

The review used two isolated source archives. The first contains the lower bound, a matching upper bound, and the inhabited examples at every width. The second adds the actual calls and fixed first-order declaration. [Bound revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/18fa7c2051f89fb1e5a9e05f12bdabdb9d5c5b67) · [Caller revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/7c059aba92f91a68d87886cb04639ca5114224c8)

- The [bound client](2026-12-11-packed-client.lean) constructs a width-three instance. Its three universal leaves are pairwise inequivalent, all are inhabited, and its observer has the required kind. It rules out zero coordinates and checks that a repeated leaf can be decoded from one stored point. Pairwise inequivalence is a real hypothesis of the leaf-count bound.
- The [caller client](2026-12-11-packed-callers-client.lean) verifies the order of all eight type arguments in the request and reconstructs an Fω typing of the original raw term at that type. It exercises both a lookup of the fixed high declaration and a lookup of the chosen F₁ declaration at the same requested type. It instantiates the result at width three. The replacement is quantified before the width.
- The lower bound permits all closed, well-kinded Fω decoders of the indicated arity. Their inputs are the stored evaluations of F. The bound needs agreement only at identity and duplication. Its matching F₁ construction works for every F. In the caller theorem, different widths may choose different observers and requested types.

The reviewer ran the focused Lean kernel checker from both archives. The first archive also passed all 36 repository tests and the then-current 1,671-declaration formal gate. Both external clients passed in isolation.

From `formal/`, run `lake build FrontierResearch.Lowering.PackedObservation FrontierResearch.Lowering.PackedCallers`, then the two commands below. Both clients passed on the combined proof tree with Lean 4.33.1. The main lower-bound and caller declarations use only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env lean ../reviews/2026-12-11-packed-client.lean
lake env lean ../reviews/2026-12-11-packed-callers-client.lean
```

These checks cover reconstruction from stored evaluations and one fixed high declaration of E. The general same-term construction in [Q004](../research/questions/Q004.md) remains open.
