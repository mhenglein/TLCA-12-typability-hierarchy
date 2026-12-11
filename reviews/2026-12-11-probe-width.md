# Review of the sharp bound

The [proof](../research/claims/C190.md) keeps k at the same closed type when comparing one first-order binder, two first-order binders and one order-two binder. The [Lean checks](2026-12-11-probe-width.lean) use a ternary constructor in the negative case. The quantified theorem covers every first-order kind. The positive first-order check uses a binary and a unary constructor and supplies the argument to N, with k and z in separate slots.

The relation excludes the ordered pair (1,2), while both (1,1) and (2,2) are related. This justifies using the same constructor expression in two related environments. The split into two avoidance cases depends on every input kind being proper. Higher-order arguments need not satisfy that step. The substitution theorem and conversion soundness are both needed, since the type expressions extracted from the lookup can contain redexes.

Independent readback confirmed that `higher` actually consumes the inner order-two binder at two distinct projections. Only the outer copy is unused. The control changing k to accept U → U restores the very same lambda at the empty list. A fixed-context bound does not exclude other choices of context or type.

From `formal`, run `lake build` then `lake env lean -t 0 ../reviews/2026-12-11-probe-width.lean`. [Integration evidence](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/165)
