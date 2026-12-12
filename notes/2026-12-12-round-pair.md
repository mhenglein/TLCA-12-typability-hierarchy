# Sharing a function while it still has work to do

[Plan for Q184](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/184#issuecomment-7642298125) · [Self-application test Q185](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/185#issuecomment-7642475946) · Base `b75b4084f7955be1d57b359efc96f0ebed800d0c`

## Test

With a normal operand, [C205](../research/claims/C205.md) can use an identity probe immediately. In two positive parallel developments the first round may copy a reducible operand. A declaration computed by inspecting just that syntax need not say what it returns. Can the last round itself determine enough information to type the original?

## Route and repairs

1. Separate being called from being passed as an argument. For a final variable we must retain its actual assigned type. If a parameter of a visible lambda is never called in its developed body, give it a fresh type. The identity must be able to return this very type.
2. Induct on the first development under a simultaneous substitution. Commit `5e3d571` made the four supporting statements explicit arguments of the induction. They were obligations at that revision.
3. For the scope changes, distinguish term indices from type indices. Generalizing a new domain shifts the old free types but leaves the bound variable at zero within an existing quantifier. See `9acec4a`.
4. For a used copy, invert the last development including a contracted enclosing application. To remove the extra binder, rename its development down, then back up. Both normal endpoints of the shifted input must agree by [C147](../research/claims/C147.md). This avoids a second induction on the shape of every shifted development.
5. For an extra round of self-application, classify the input by what the last development of V V does. The result type under a fresh X gives a unary constructor. A separate induction builds the whole list under the same declaration. It does not assume a uniform result type for the different calls.

## Outcome

[Two developments](../research/claims/C208.md) and [a third for self-application](../research/claims/C209.md) have proofs without the four extra premises at `b89a2d2`. The [review client](../reviews/2026-12-12-round-pair.lean) distinguishes ordinary steps, two rounds and three rounds and tests an input which fails the self-call condition. [Review and replay](../reviews/2026-12-12-round-pair.md)

[Q186](../research/questions/Q186.md) allows all operators at three rounds. Arbitrary erasure is also still open under the Fω premise. The published 1993 occurrence condition is not used in either proof.
