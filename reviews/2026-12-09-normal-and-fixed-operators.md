# Independent reviews of normal retyping and the fixed-operator reduction

Two reviewers used separate clean archives and checked the public declarations against the research questions. Their scratch proofs were outside the repository. The integrated audit also includes the declarations added after these reviews.

## Exact retyping on normal terms (C052)

The reviewer built `FrontierResearch.Lowering.NormalProducer` at `10c59de` using Lean 4.33.1, then ran `python3.12 scripts/check_formal.py`. The 845 declarations in that revision passed kernel replay. The reviewer read the ordinary context, the normality premise, the result grammar and the three rules of `Simple`. The rule for lambda explicitly requires an ordinary domain. `Simple.result_ordinary` proves that each such derivation has an ordinary result, including at each subtree.

- A separate proof retyped K at its exact two-variable prenex type. A second example lowered an open application with ordinary declarations A and A→A. The reviewer also checked the higher-order generalization and instantiation in `twice_control`.
- `normal_at_W` assumes only a closed Fω typing at W and zero raw redexes. The second projection λx.λy.y is normal and has type ∀A B.A→B→B. If it had W, the uniqueness theorem would equate it with K. The reviewer checked the resulting contradiction in Lean.
- The scratch results used `propext` and `Quot.sound`. The prenex hypothesis excludes a polymorphic input such as the first W of W→W. The kernel inventory in the next commit registers the strengthened result theorem for ongoing replay. [Reviewed Lean file](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/10c59de/formal/FrontierResearch/Lowering/NormalProducer.lean) · [Claim C052](../research/claims/C052.md)

## Projection guard and the fixed operator (C051 and C053)

A second reviewer inspected `1189f83` and built `FrontierResearch.Lowering.FixedOperator` from a clean archive of `013263e`. The full formal check passed with the 786 declarations in that revision’s aggregate inventory. The reviewer separately compiled the new module and scratch theorems, checked their axioms and traced the closure and recovery steps for open inputs.

- For u = λx.x the reviewer derived the exact Fω and F₁ judgments for the canonical operator at W→W.
- For the closed loop u = (λx.x x)(λx.x x), the existing head-normalization theorem rules out any F₁ typing. Pointwise reflection then rules out the exact F₁ type W→W for its canonical operator and any F₁ type for that operator applied to K. The loop also lacks a source typing, so it falls outside the full-collapse equivalence.
- The identity operator applied to K supplied a second positive application test. For an arbitrary closed normal non-erasing p at the source type W→W the equivalence asks only for some F₁ type of p K. The exact claim in both directions applies to the canonical p constructed from u.
- The pointwise equivalence requires only that u be closed. The statement equivalent to the full conjecture ranges over closed u with an Fω typing and reaches open terms by abstraction and recovery. The inspected declarations used only `propext`, `Quot.sound` and, where needed, `Classical.choice`. [Reviewed Lean file](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/013263e/formal/FrontierResearch/Lowering/FixedOperator.lean) · [Projection guard](../research/claims/C051.md) · [Fixed-operator theorem](../research/claims/C053.md)
