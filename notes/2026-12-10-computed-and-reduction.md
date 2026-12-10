# Retyping a computed call and reducing a counterexample

10 December 2026. A003, Q068–Q072. Base [e5e8c2b](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/e5e8c2bd459de75d918bc51e961178d713926171).

## Is the difficult call free or bound?

For Q072, read only the original Fω proof. At each high instantiation, follow function positions to the head. A free variable can be assigned ∀X.X. It supplies any proper type in one instantiation at kind ★. An application with that head keeps this ability if its arguments can be typed. Under a kind generalization, specialize the internal proof at a closed constructor and keep its term-instantiation kinds fixed. This proves an unconditional source-side criterion. If the head is bound by a term lambda, it may also have to accept an actual value. Q069 handles a different case, where a computed subject supplies the identity type. [Free-head theorem](../research/claims/C074.md) · [Computed-instance result](../research/claims/C071.md)

## Which contractions preserve a proposed witness?

For Q068, follow the unique occurrence through an arbitrary F₁ typing. Quantify its declaration over each type binder it crosses. Reverse the typing on a whole finite path and run the reducer until it stops. For Q070, reduce an erasing redex with a closed operand and retain the operand as a second typing problem. Both children are smaller. For Q071, challenge the remaining class with a program that duplicates the identity. Place the closed normal projection operator p from C053 behind the shared head. Reduction exposes p K, so any F₁ result suffices to recover the original obligation. [Single use](../research/claims/C070.md) · [Closed erasure](../research/claims/C072.md) · [Sharp occurrence threshold](../research/claims/C073.md)

## Limits and checks

These results concern the repository’s curried presentation. The syntactic reductions preserve the evidence needed to recover an F₁ typing of the original raw program. Higher-order instantiation at an arbitrary locally bound producer still needs a general argument. The 1993 announcement does not state the printed occurrence predicate. The source audit records the digitized-volume gap separately. [Independent checks](../reviews/2026-12-10-reductions.md) · [GHR93 source audit](../sources/ghr93.md) · [Presentation comparison](../research/questions/Q009.md)
