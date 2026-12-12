# A normal result after development

Issue 176 · 12 December 2026 · base cc68a77c3b735fbebe72b79e5b7b158489c5cc6d

A closed normal lambda can use ∀X.X → ⊥ for its outer variable. Can we keep that declaration when the body reaches normal form after an innermost step?

Record a development in an environment replacing each variable by its developed result. Keep the original typing and the following invariant. If the developed result has no leading lambda then its chosen type is ⊥ or ∀X.X → ⊥. Either declaration lets it consume an argument of any type and return ⊥. A developed lambda only needs one chosen type, since it cannot be applied in a normal result.

At a beta contraction, first develop the argument. Use its chosen declaration at the marked variable and the developed argument as that variable's image. The induction on the body now types the unreduced application. Test a contraction to normal form with a normal discarded operand. For a parallel development requiring positive use, derive normality of each substituted argument from the normality of a surviving copy. No general subject expansion is assumed.

## Q177

Return to unrestricted typability for a single contextual contraction to a fully normal result. Give all variables type ⊥, including variables bound by surrounding lambdas. If the argument survives, it must be normal and the construction above applies. If erased, type the normal contractum with the same invariant and use a separate typing of the argument in the same bottom context. Rebuild through arbitrary contexts. Test an open nonnormal erased term and an erased divergent one. Then inspect all single steps of any proposed critical term.

## Outcome

[The singleton theorem](../research/claims/C201.md) works for a normal result after one step with a normal operand, even an erased one. The parallel version requires positive use in each developed body. Every innermost step of a last failed singleton must leave another redex.

[The full typability test](../research/claims/C202.md) needs only a normal one-step result and a separate typing of the operand. Without that last premise, erasing a divergent term gives a counterexample. Both situations are checked in the [review client](../reviews/2026-12-12-singleton-development.lean). The [two-step case](../research/questions/Q178.md) still lacks a common declaration across the exposed calls.
