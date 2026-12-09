# Projection splicing and the first compound argument

9 December 2026. The investigation started from [`65078bc`](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/65078bc648308c23043a9064b7b7b21f43a9e91b). This concerns the exact-type route in Q051–Q052. Questions Q053, Q054, Q055 and Q057 are resolved in the formal calculus. Q056 stays open.

## Question

For the normal closed term λr x y.r s t v₁ … vₙ, which part still needs a first-order typing? Here r has the polymorphic first-projection type W, x:A and y:B. All arguments may use x and y. The target for the closed term is W→W. [Statement and proof](../research/claims/C056.md)

## Method and result

Extract a typing for the discarded argument t before β-reduction. Supply the first projection for r to select s v₁ … vₙ. In the reverse direction, follow the typing of this selected application and put r s t back at its head. The two independent implementations carry the construction through quantifier and conversion rules. The formal statements allow arbitrary well-scoped raw components. Normality is used when showing that t automatically lowers and in the positive result for trailing variables. The negative controls separately reject a wrong selection, an untypable discarded argument, and a reference to r inside an argument. [Review and commands](../reviews/2026-12-09-projection-splicing.md)

One candidate for making the problem easier was to permit just one unused binder. A guarded closed payload rules this out. Even with only one use of the outer r and three arguments, the exact typing test is equivalent to full collapse if one binder can go unused. A second strengthening would give a simply typed proof for every non-erasing compound operand. The concrete term (λz.(z z) x) I refutes that strengthening. It has an F₁ typing using the polymorphic identity type. [One unused binder](../research/claims/C057.md) · [Compound example](../research/claims/C059.md)

## Next question

Can the original redex keep its F₁ typing when all its binders are used and a trailing argument is a compound term? When a reduction to normal form is given, exactly one component can contain the free x, used once. All other components are closed. Duplication of such closed terms can still require polymorphism. [Q056](../research/questions/Q056.md) · [One occurrence under substitution](../research/questions/Q058.md)

## What the next tests established

Once-used parameters allow reverse substitution at the exact simple type. If every bound variable occurs once, each reduction removes exactly two lambda or application nodes. The resulting normalization proof covers compound operands and gives the type back to the original program. With duplication, the repeated uses may still need polymorphism. At the fixed identity type U, one independent normal head argument is forced to be I. A family with two head arguments already encodes the unrestricted typability question. [Single-use expansion](../research/claims/C060.md) · [Ordinary-type lowering](../research/claims/C061.md) · [Two-argument test](../research/claims/C063.md)

In the two-atom context for Q056, fixing the sole operand to I retains the full non-erasing subquestion. A fresh guard in the normal head can represent every original non-erasing computation at A. The stronger claim that this also cures an unused binder fails even for (λz.x) I. [Construction and control](../research/claims/C062.md) · [Review](../reviews/2026-12-09-identity-and-linear.md)
