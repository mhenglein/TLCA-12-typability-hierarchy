# Review of finite sharing for the first projection

## What was checked

TLCA #12 asks about every pure Fω-typable lambda term. The result here fixes K = λx.λy.x and an arbitrary closed Fω declaration A of K. Every request is a lookup from that same A. The existential for the replacement P comes before the quantifier over callers. It can depend on the finite family. An arbitrary higher-order interface inside a program remains outside the result. [Original problem](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Finite sharing](../formal/FrontierResearch/Lowering/FiniteProjection.lean)

The source and finite construction were written in separate worktrees. The source contributor checked both directions of the two-arrow form and an external instance at ∀X.∀Y.X→Y→X. The finite-construction contributor checked different caller contexts, zero callers and a discarded domain that depends on a middle binder. The branches joined at their published module interfaces. [Source theorem](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/9f0517be73f2a53f88beddcb2862d56ad9acf24b) · [Finite construction](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ffefc30dee9c9f333589e5e74ad3089388ec6a04)

## Clean external client

The integrator built the public modules from a clean archive of [fb682bd](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/fb682bdeacf526ba80af20197e906ed2995f1a49). The target build passed all 146 jobs. An outside Lean client stated the finite theorem directly in terms of the two calculi, without using the project’s definition of finite sharing. It independently checked the converse by embedding the chosen F₁ supplier and its lookups. The same file ran these tests.

- Two callers kept different open kind contexts, [★] and [★,★]. The second request referred to an outer variable below the second universal. Both obtained one shared closed declaration.
- Two callers assigned different higher-order constructors to a free source parameter H. They applied H to the closed constructor λZ.Z. The resulting types differed, and the automatic specialization theorem preserved both.
- The empty family is possible at a source with a visible higher-order quantifier in its discarded domain. That source gives a typing of K and the discarded domain has a closed inhabitant. Lean rules out any exact first-order caller there.
- The program (λf.λk.k f f) (I K) retains its supplier redex. Its two marked lookups are incomparable. The unrestricted operations in those lookups end at proper first-order types. The remaining derivation satisfies the explicit `Covered` conditions.
- For Church numeral one, the argument domains in [C095](../research/claims/C095.md) have closed F₁ inhabitants. The same-type contraction fails in Fω by inversion at two distinct normal arrows.

`#print axioms` for `FiniteProjection.all_finite` and `FiniteProjection.application` returned `propext`, `Classical.choice` and `Quot.sound`. [Permanent controls](../formal/FrontierResearch/Lowering/ProjectionExamples.lean) · [Church numeral one](../formal/FrontierResearch/Lowering/AppliedIdentityBoundary.lean)

## Combined proof and audit

The final source inversion uses the existing lambda and variable lookup lemmas for both arrows. Identity and K now use the same finite selector construction. K applies it beneath the middle binders and uses the same selector for the ignored argument. After combining these changes, `lake build` passed all 197 jobs and the outside client passed again. [Combined proof](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/048ab2fd3f9c5387f0c965e57df9d29bfb6834a6) · [Shared selector](../formal/FrontierResearch/Lowering/VectorFamilies.lean)

From a clean checkout at [e4b3634](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/e4b36342beeb592a8d3e52365f12ee60ff00f06a), `python3.12 scripts/reproduce.py --formal --output <new-directory>` passed all 36 infrastructure tests. Lean 4.33.1 checked the exact axiom lists for 1,500 declarations. Its fresh kernel replay passed. The experiment registry contained no runnable bounded search for this proof.

## Independent reading

A fresh reader recorded the claims from the original TLCA statement and C093–C095 before opening Lean. They then built the two example modules in a clean archive of [048ab2f](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/048ab2fd3f9c5387f0c965e57df9d29bfb6834a6). All 146 target jobs passed. The reader confirmed that callers start from one fixed source type, that one replacement serves the family, and that each caller can retain its own first-order kind context. For a complete program the proof additionally requires a path to K contracting single-use binders and the explicit conditions in `Covered`. [Original question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Lean statements](../formal/FrontierResearch/Lowering/FiniteProjection.lean)

The reader independently constructed two calls from ∀X.∀Y.X→Y→X, at U→U→U and V→V→V, where U = ∀X.X→X and V = U→U. Their outside Lean file checked the common replacement, the empty-family case, the higher-order discarded-domain control and the numeral-one contraction counterexample. It also checked the permanent two-call example with a middle binder. The reader found no gap in the projection result. The numeral-one example rules out preserving one exact type by contraction. Finite sharing for the expanded term remains open. [Projection controls](../formal/FrontierResearch/Lowering/ProjectionExamples.lean) · [Contraction result](../research/claims/C095.md) · [Open question](../research/questions/Q087.md)
