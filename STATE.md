# Current research state

**TLCA #12 remains open.** It suffices to check closed programs with exactly one β-redex in the entire term. The argument of that redex is always the identity, the program has the fixed Fω type ∀A B.A→B→A, and it returns the first projection in exactly three head steps. If any Fω-typable program fails to have an F₁ typing, one in this class fails too. Every program with zero redexes has an F₁ typing. [Proof and worked construction](research/claims/C048.md) · [Lean equivalence](formal/FrontierResearch/Lowering/SingleRedex.lean)

A term is F₁-typable exactly when it has some Fω proof using only first-order kinds at its type instantiations. A proof meeting this condition may still contain higher-order quantifiers, arguments and declarations. A higher-order instantiation can also be removed when its value comes directly from a quantifier introduction, through any number of type conversions. Both results preserve the identical term and allow open assumptions. [Two-way proof](formal/FrontierResearch/Lowering/LocalReduction.lean) · [Ordinary instantiation theorem](research/claims/C022.md) · [Removing introduction–elimination pairs](research/claims/C024.md)

The source domain, result and raw function body now determine a shared F₁ declaration on a checked class. A closed test passes computed results to a second shared function at two different groupings. For self-application, the same declaration fails at every selector width, including zero. The term itself has a simple F₁ typing. [Inferred declaration](research/claims/C039.md) · [All-width obstruction](research/claims/C040.md) · [Source-side question](research/questions/Q034.md)

One observation H G can be replaced by a proper variable at the result and at an assumption throughout any Fω body. With several closed monomorphic inputs, the outputs from one H must agree after every type arrow is replaced by its left operand, or after every arrow is replaced by its right operand. Even two distinct inputs cannot take two distinct proper variables. The open step is to carry the relations a shared function actually needs into an F₁ typing for its whole body. [One-observation equivalence](research/claims/C041.md) · [Monomorphic output invariant](research/claims/C042.md) · [Exact two-input decision procedure](research/claims/C043.md) · [Decision procedure for every finite family](research/claims/C044.md)

A closed producer can now take independently chosen proper types on any finite family of β-distinct closed monomorphic unary constructors. One observer reads their arrow trees in the translated derivation. Its order stays four as the family grows. Both judgments are in Fω. The rule for an open variable with its original declaration still has the obstruction in C045. [Finite-family theorem and example](research/claims/C050.md) · [Open variable](research/claims/C045.md) · [Exact F₁ type for normal producers](research/questions/Q050.md)

**The full numeral family fits F₁.** For every pair of naturals, the raw term `(Nₘ Nₙ) K` has a first-order typing. The proof uses unary type constructors and preserves the result type from #5. The general implication for arbitrary Fω-typable terms remains open. [Ordinary proof](research/claims/C001.md) · [Lean proof](formal/FrontierResearch/Problem5/F1/Q010.lean) · [Independent checks](reviews/2026-12-08-first-order.md)

For the closed unary inputs in #4, one fresh proper variable distinguishes exactly the β-conversion classes. Packaging that observation as a universal type loses the ability to evaluate it by a fixed type constructor. The inputs λZ.Z and λZ.Z→Z already rule out this decoder inside #4’s closed monomorphic fragment. [Unary code theorem](research/claims/C036.md)

A finite list of stored values G A₁,…,G Aₙ can supply G B for every closed unary G exactly when B is already one of the test points up to β-conversion. Every fixed finite list misses an inhabited B, even for the two monomorphic inputs above. The remaining lowering problem allows the list and surrounding types to depend on the source derivation. [Recovering a monomorphic input from one observation](research/claims/C037.md) · [Finite observation theorem](research/claims/C038.md)

## What is checked

| Result | Evidence |
|---|---|
| The kind grammar admits exactly kinds of numerical order at most one. Constructor conversion preserves the kind of both endpoints and every intermediate expression. | [Rules](formal/FrontierResearch/Problem5/F1.lean) · [Order and substitution](formal/FrontierResearch/Problem5/F1/Boundary.lean) |
| Every restricted typing gives an Fω typing of the same term, in the same context, at the same type. | [Embedding](formal/FrontierResearch/Problem5/F1/Embedding.lean) |
| The general numeral proof uses one unary constructor at a time. Its result contains exactly `n^m` extra arrows with a fixed domain. | [Theorem and inductions](formal/FrontierResearch/Problem5/F1/Q010.lean) · [Boundary cases](formal/FrontierResearch/Problem5/F1/Boundary.lean) |
| Finite variables indexed by normal form preserve and reflect rigid applications; a first-order body respects that choice after substitution. | [Canonical slots](research/claims/C003.md) · [Conversion](research/claims/C004.md) |
| A shaped derivation can erase one free H throughout. A single-observation scheme can be passed, returned and used under an outer unary type binder. | [Fixed H](research/claims/C005.md) · [First-class schemes](research/claims/C010.md) |
| A finite annotated subject can be typed in Fω with one outer high universal and in F₁ with ordinary universals. | [Finite introduction](research/claims/C007.md) |
| New quantified schemes may be introduced below live assumptions, with different binder widths and nested scopes. A returned scheme can be instantiated even when its observed output itself needs retyping. | [General rule](research/claims/C012.md) · [Interacting term](research/claims/C013.md) |
| Independent observations can ask for an uninhabited type. Convertible source types return identical codes in the same observation context. | [F₁ model](research/claims/C014.md) · [Source type checker](research/claims/C015.md) |
| The same finite proof can reject every shared table. Ordinary first-order applications to bound arguments can also lie outside the table grammar. | [Growth](research/claims/C018.md) · [Bound argument](research/claims/C019.md) |
| The earliest rank-one example we located is Urzyczyn's 1991 report about 22K. The 1993 lowering result has an occurrence restriction. The editors flag the 1997 collapse argument as incorrect. | [Literature guide](sources/literature.md) · [Search scope](sources/search-log.md) |

## Where to contribute

| Issue | Independent next question |
|---|---|
| [#4 · Specialization](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/4) | How far do the fixed-head and shared-declaration theorems extend? [Exact checked cases](research/questions/Q004.md) |
| [#21 · Recovering a whole derivation](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/21) | Which additional raw proofs can be retyped when the finite-table test fails? [Checked condition](research/claims/C017.md) |
| [#26 · Distinct observations](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/26) | Track an input that can depend on the higher-order binder itself, or a family passed through more than one generic function. [Known cases](research/questions/Q026.md) |
| [#30 · Introductions](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/30) | Recover the declaration of a producer that uses type instantiation inside its body. [Checked fragment](research/questions/Q030.md) |
| [#34 · Shared function declarations](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/34) | Derive one declaration that supports the original function body and every caller, including an argument used at several high instances. [Checked function class](research/claims/C039.md) · [All-width counterexample](research/claims/C040.md) |
| [#50 · Normal producers](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/50) | Can a normal program keep its exact independently quantified arrow type in F₁? [Normal-term question](research/questions/Q050.md) |
| [#48 · Terms using every binder](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/48) | Can a non-erasing context force a helper to recover the input typing? The plain replacement fails even with an inhabited helper. [Counterexample](research/claims/C049.md) · [Open question](research/questions/Q048.md) |
| [#24 · Ordinary constructors](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/24) | Extend the mixed ordinary g X and finite-scheme rules to every ordinary substitution. [Exact obstruction](research/claims/C029.md) [Checked case](research/claims/C025.md) |
| [#25 · Separate tables](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/25) | Nested finite schemes can return themselves at every depth. Determine when different high binders need coordinated choices. [Source conditions](research/questions/Q025.md) |
| [#5 · Separation](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/5) | Can shared uses of one declaration force order two under *every* choice of typing? The numeral family provides a control. |
| [#6 · Prior proof](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/6) | Which step in Małecki's 1997 argument fails? The editorial warning gives no lemma or counterexample. |
| [#7 · General conjecture](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/7) | Must a closed, source-typable application of a normal abstraction to the identity in the three-step class have an F₁ typing? [Equivalent restricted test](research/claims/C048.md) |
| [#8 · Partial lowering](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/8) | Find the theorem pages for the 1992 manuscript or the 1993 publication. The source audit lists verified print holdings. [Source audit](sources/ghr93.md) |
| [#9 · Presentation comparison](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/9) | Which direction relates Girard's saturated connective syntax and the curried formal syntax? Prove the direction a general result needs. |

See the [contribution guide](CONTRIBUTING.md) before claiming an issue and the [research index](research/INDEX.md) for the record behind it.
