# Review of the shared identity and finite-input producer proofs

## Repeated substitution and incompatible calls

An independent reader built clean archives of [6763297](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/67632973eb01bf2d1e388b11cbd8165d7eb8239a) and [80434e9](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/80434e9067ede6894119362dd7325a6a0ca57715). The reader compiled the affected modules directly and added small Lean clients outside the repository.

- At 0, 1, 8 and 32, the count of copies in the open chain is n+1 and the term has the claimed F₁ judgment. `identity_beta` retains the exact simple type. The reader checked the asymmetric target on the identity and its application, and the impossibility of the two uses for one shared declaration.
- A separate Ω control used a context containing an order-two kind and requested a quantified result. `first_lookup` needs first-order kinding of the requested result only. `Anchor.trace_lookup` does not require a first-order source derivation. Replacing a monomorphic declaration α→α in an unrestricted consumer preserves its exact result.
- A separate integrator control gives I the type ∀H:(★→★)→★. H G→H G, with G = λX.X. An actual high-order instantiation yields A→A. Lookup from U then recovers both a first-order alias of U and the original higher-order declaration. The declaration itself is outside first-order kinding. [Proof of the restriction and reconstruction](../formal/FrontierResearch/Lowering/IdentitySchemes.lean)

The checked ordinary-reduct theorem uses `Classical.choice` from normalization. The shared restriction and reconstruction theorems used only `propext` and `Quot.sound` in the direct axiom readback.

## Finite-input producers

The integrator checked the worker’s [ac00934](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ac00934b46b4769e319173a1f6907a287ffb6666) proof and compiled `finiteProducer_test_first` for the earlier three-input witness. A further [two-input control](../formal/FrontierResearch/Lowering/ProducerExpansion.lean) gives (λz.(z z) K) I the independent scheme ∀B A.A→B→A. Its outer binder occurs twice and both independent parameters occur in the result. The path after the outer contraction takes (I I) K to I K and then K. Only those later contractions need once-used binders. The normal endpoint K has an unused binder.

## The exact test for a given declaration

At [696765f](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/696765ff93071814c90224388994ffef36d5d3b1) the independent reader built `IdentitySchemes` in a fresh archive, compiled the source directly, and constructed unrestricted- and first-order lookup proofs for a type-level redex open in X that normalizes to X→X. The redex and its normal form were proved syntactically unequal. Both equivalences work for arbitrary indices and contexts under the displayed kinding and lookup premises.

The reader also constructed inhabitants of U→(U→U) in both systems and checked the negative lookup. The positive target U→U has no atomic A→A lookup when used as the original declaration. A separate executable run returned `[true, true, true, false]` for the genuinely higher-order declaration above, a reducible synonym of U, U→U and U→(U→U), respectively. The five decision and boundary theorems used only `propext` and `Quot.sound`. [Checked declarations](../formal/FrontierResearch/Lowering/IdentitySchemes.lean)

## Passing from individual calls to a program

The integrator read the [whole-consumer proof at c87396c](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/c87396cf37627930f2ef98f4a1049fa93dc478ed). In the marked case, the replacement receives the typing judgment *after* the high instantiation. At a lambda, both contexts receive the same local declaration. Under kind generalization, the certificate shifts and U stays closed. The initial closed corollary was specific to one example. [ee3799c](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ee3799c7d017f05731abeedf9f1624d77f6e0028) adds the corollary for an arbitrary admissible body, using the executable declaration test, and a direct F₁ derivation for the rejected trace's raw subject.

A separate open example uses the same order-two P and the term (λz.z (z x)) I with a free variable x:A. The source has exactly two higher-order instantiations and fails `firstOnly`. The generic theorem reconstructed a trace at exactly A in [x:A] and proved F₁ typability of the original application. Direct axiom inspection of `identity_beta_trace`, `identity_beta` and the negative trace used only `propext` and `Quot.sound`. Exactness here concerns the reconstructed Fω trace. The F₁ conclusion of the general program theorem is typability.

The [issue 66 handoff](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/66) records the commit-specific independent readback and the integrated kernel replay. [Replay instructions](../formal/README.md)
