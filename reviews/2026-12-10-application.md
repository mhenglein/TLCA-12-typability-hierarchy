# Review of the shared application in Church numeral one

The original TLCA question asks about the existence of some F₁ typing for every Fω-typable pure lambda term. The results here study a stronger requirement for the particular term E = λf.λx.f x. A single F₁ declaration must serve specified exact first-order calls. The direct theorem can choose its declaration after seeing the finite family. The two fixed-declaration theorems choose it before seeing any source parameters or callers. [Original TLCA question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Finite case](../research/claims/C097.md) · [Fixed-declaration cases](../research/claims/C099.md)

## Integration checks

The source and finite-family proofs were developed in separate worktrees. The source contributor replayed the inversion module and its polymorphic controls. The integrator read the nested certificate to check both lookups occupy the same application leaf, obtained finite families from actual lookups, and tested two incomparable inhabited requests in a closed unreduced program. A separate contributor proved the single-caller projection and its controls. The integrator strengthened its public signature so that both projected lists are chosen before **all** template equalities. [Source](../research/claims/C096.md) · [Single-caller equality](../research/claims/C098.md)

The negative result substitutes the well-kinded binary arrow constructor into a claimed conversion and distinguishes two closed normal forms. The positive factorization test uses D(Y) = R(Y) = Y→Y and V(X) = H (λZ.Z) → X. Both x and f have closed identity inhabitants at the two exact requests. The proof checks those requests are incomparable in Fω and served by the same fixed F₁ declaration. [Negative test](../formal/FrontierResearch/Lowering/ApplicationDependency.lean) · [Positive test](../formal/FrontierResearch/Lowering/ApplicationFactorization.lean)

## Scope

The complete program rule assumes the supplier reduces through single-use contractions and that the rest of the client trace has the required first-order premises. The factorization theorem assumes an explicit unary dependency shared by both sides. Extracting such a dependency or a different valid common declaration from an arbitrary source is still open. The 1993 announcement supplies no verified occurrence predicate to remove either assumption. [Remaining question](../research/questions/Q089.md) · [Primary-source audit](../sources/ghr93.md)
