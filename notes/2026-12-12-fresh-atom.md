# Can a System F test enforce the atomic type needed by Q056?

12 December 2026 · Q236 · tlca12-atom · base `5dfcfabf98925c40586703cd1b9ca745110c5904`

## Test before generalizing

[Dudenhefner, Lemma 17](https://www.ps.uni-saarland.de/Publications/documents/Dudenhefner_2021_SystemF.pdf#page=3) uses a raw term to constrain x to A → A for fresh A in a System F typability question. If the same implication held for F₁, the variable could help require exact atomic results in [Q056](../research/questions/Q056.md). Test its empty-context implication first. The paper uses a restriction on vacuous quantifiers after its Lemma 13. The repository's F₁ has the ordinary unrestricted rules for first-order kinds. A failure here concerns the direct transfer only.

## Route and falsification

Use M = λz.(x z) z. Prove no typing at all when x is declared at A → A, by showing that the additional application cannot start with the atomic result A. Check implicit generalization, instantiation and conversion and the shift under z. Use the stronger Fω rules for this exclusion.

For the closed test J use one unary type constructor H. Set D(H) = ∀a.H a → H a and S(H) = ∀b.D(H) → D(H). Give y the type ∀H.S(H) → S(H). Write U = ∀a.a → a. The identity constructor makes D equal to U. The constant constructor returning U makes D equal to S at the identity constructor. Test y y using these two instances, and y Δ using the first. Check each conversion and every quantifier, including the unused b. On the other side allow z the type ∀a.a to supply two different inputs. Independently compare the exact syntax to the source, test an actual rigid typing as a positive control, and replay the library and audit.

## Stronger control

The first construction uses z twice and takes its type to be ⊥. Try instead λz w.x z w, with z:D(H) and w:H U. Every variable occurs once. Specialize x z at U to get H U → H U. Both positive judgments now check in Lean. Exclude an atomic typing of each original payload before drawing a conclusion about reflection.

## Second test, Q237

The [positive proof](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/b4666896fd39cd5611af6463f77e40dd60705c6e) and [exclusion](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/1dde55c82f80506e96efbf0507471f518123db3c) prove the direct extension false. But the first declaration leaves b unused. To test a stronger restriction, keep the linear payload. Define a checked copy of the six F₁ term rules that requires non-vacuous types, including at every instantiation. Prove it forgets to ordinary F₁. Reject the earlier scheme with that predicate.

For unary A,B use H with three proper inputs and P = H (B U) (A U) (A (B U)). Now D(H,B) = ∀A.P → P and S(H) = ∀B.D(H,B) → D(H,B). Giving y the scheme ∀H.S(H) → S(H) allows a new choice of H per use. Try H b a c = c for y Δ. The parameter A can take the constant family returning D(H,B). For y y take H b a c = ∀Z.(b → a → Z U) → (b → a → Z U). Under B on the right take H′ p q r = B U → p → q. Compare D(H,B) with S(H′) and track B across both binders. All abstractions here take proper inputs. Check the universal binders in typing judgments, including the instance arguments. Do not infer a general elimination theorem from this one example.

## A possible repair, Q238

Maybe another call y (K u) rules out the earlier scheme. Try every finite list of closed inputs, with no common typing assumed for the inputs. Test both the empty list and a list with distinct terms. In the unrestricted first-order calculus allow y to quantify over two unary constructors. Separating the two sides of D = ∀a.F a → G a permits one call to choose any closed arrow domain and codomain. Obtain these from the empty-context arrow lemma. Recheck the original two calls and the linear payload under this new scheme. To rule out the repair, show that the entire test types exactly when every listed term does. For necessity, recover the raw arguments without reducing any part of the program.

## Outcome

The direct transfer fails with both payloads. [C252](../research/claims/C252.md) proves the full negative implication by combining an actual closed F₁ typing with exclusion of all result types under the required declaration. [C253](../research/claims/C253.md) removes reliance on unused universal binders in the term derivation. [C254](../research/claims/C254.md) gives the finite-list equivalence separately in ordinary F₁. Each claim has an [independent check](../reviews/2026-12-12-fresh-atom.md). The [next question](../research/questions/Q239.md) concerns arbitrary functions from a type to itself.

The obstacle concerns forcing a type in a larger calculus. A negative answer to TLCA #12 would need an Fω-typable term with no F₁ typing at all. Here J has an F₁ typing, while M fails under one prescribed form of declaration even in Fω. The proof neither uses nor recovers the 1993 occurrence condition.
