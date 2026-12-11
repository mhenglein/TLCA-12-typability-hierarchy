# Review of the finite observation and result-recovery theorems

The original question quantifies over every raw term with some Fω derivation. These theorems start from an identified source derivation. Neither supplies a procedure for finding a suitable derivation for every term. [Original TLCA statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html)

## Scope and direction

- In the table proof, H is a fresh variable. Two distinct normal inputs give distinct neutral expressions H Gᵢ. Actual later substitutions for H can identify their outputs. The construction only needs to put H Gᵢ back for each slot when recovering the original closed declaration.
- In the producer proof, a lookup starts at the inferred declaration p and recovers the original S in Fω. Composing this with an actual use of S gives a use of p. The first-order lookup theorem then recovers the requested endpoint. There is no assumption that a variable declared at S can have type p.
- In the endpoint theorem, only term-level type instantiation kinds are bounded. The test also requires two valid substitutions and a convertible first-order image of the result that returns to the original result. These are conditions on the type. The source derivation supplies the typing of the raw term.
- The finite test and the endpoint test have different scopes. A trace can qualify under one condition even if its intermediate annotations fail the other. The conclusions about a full client also require its coverage derivation. A rejected derivation or pair of substitutions leaves existential F₁ typability open.

## Independent reading

A separate reader checked the lookup direction, order of quantifiers, actual six-rule trace, and the failure at a fresh G. The reader asked for an explicit theorem that the automatic scan finds the two intended inputs. The standalone client now proves that equality and uses `ObservedInputs.uniform` directly for the whole program. This proof uses the kernel reduction rules and the normal-form lemma. [Named control and application](2026-12-11-observation-trace.lean)

The reader rebuilt an isolated archive of `ec1ad6ddfa649bdf3b559f86e6c79bae9c556d4a`, explicitly built the new module, and replayed the observation client and three existing binary clients. The combined library now imports the observation checker through its default target. As a separate test the reader used the closed unary constructor λX.∀K:(★→★)→★.X. Fω kinds it, F₁ rejects that constructor itself, and the observation H applied to it still receives a valid slot. The standalone client records the kernel proof as `opaque_argument`. It also tests an empty table below a binder and an open assumption with a nontrivial source type. [Opaque and boundary controls](2026-12-11-observation-trace.lean)

## Replay cases

The first standalone client types λp.λk.k p p by using the same p at G(H I) and G(H D). The automatic pass finds two slots. The test proves that two outer requests are incomparable and checks both in one unreduced program. It also shows that duplicated slots invalidate reflection. In the library, `live_unary_outside` excludes H G for a fresh G and **every** closed table. [Client](2026-12-11-observation-trace.lean) · [Universal exclusion](../formal/FrontierResearch/Lowering/NeutralSlotLowering.lean)

The second standalone client uses H at λZ.X and λZ.X→X under ∀X. The returned type is the explicit ∀S.∀X declaration. A second inhabited term forwards a live unary G. The computations and the proof both reject its original endpoint for these two substitutions. [Client](2026-12-11-endpoint-recovery.lean)

At a proper F₁ endpoint, the added λ in λX.S X always disappears when the neutral operator S receives its proper argument. At unary kind, S and λX.S X remain distinct normal forms. A separate reader checked the 69-line in-place substitution proof. The image test allows any remaining kind context. To turn its result into a declaration for a supplier, the remaining context must itself be first-order. The C129 review checked the composition on an arbitrary proper B, the converse implication in the image theorem, and the strengthened negative result for the live G. Its conclusion excludes every B for the particular interpretation of S. The same file types the original inhabitant independently in F₁. [Proper-type proof](../formal/FrontierResearch/Lowering/ProperEta.lean) · [Image theorem](../formal/FrontierResearch/Lowering/ConstantQueryImage.lean)

From `formal/`, run `lake build` and then `lake env lean ../reviews/2026-12-11-observation-trace.lean` and `lake env lean ../reviews/2026-12-11-endpoint-recovery.lean`. The project audit also checks the new library declarations and replays their imported proofs with `leanchecker --fresh`.
