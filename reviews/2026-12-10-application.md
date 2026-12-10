# Review of the shared application in Church numeral one

The original TLCA question asks about the existence of some F₁ typing for every Fω-typable pure lambda term. The results here study a stronger requirement for the particular term E = λf.λx.f x. A single F₁ declaration must serve specified exact first-order calls. The direct theorem can choose its declaration after seeing the finite family. The two fixed-declaration theorems choose it before seeing any source parameters or callers. [Original TLCA question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Finite case](../research/claims/C097.md) · [Fixed-declaration cases](../research/claims/C099.md)

## Integration checks

The source and finite-family proofs were developed in separate worktrees. The source contributor replayed the inversion module and its polymorphic controls. The integrator read the nested certificate to check both lookups occupy the same application leaf, obtained finite families from actual lookups, and tested two incomparable inhabited requests in a closed unreduced program. A separate contributor proved the single-caller projection and its controls. The integrator strengthened its public signature so that both projected lists are chosen before **all** template equalities. [Source](../research/claims/C096.md) · [Single-caller equality](../research/claims/C098.md)

The negative result substitutes the well-kinded binary arrow constructor into a claimed conversion and distinguishes two closed normal forms. The positive factorization test uses D(Y) = R(Y) = Y→Y and V(X) = H (λZ.Z) → X. Both x and f have closed identity inhabitants at the two exact requests. The proof checks those requests are incomparable in Fω and served by the same fixed F₁ declaration. [Negative test](../formal/FrontierResearch/Lowering/ApplicationDependency.lean) · [Positive test](../formal/FrontierResearch/Lowering/ApplicationFactorization.lean)

An outside Lean client also quantified over an arbitrary index type and gave each index its own source declaration, outer parameters, open caller context and exact request. It put `∃ p` before the quantifier over indices. Choosing `ApplicationFactorization.declaration` once and applying `uniform` at each index checked. This tests the fixed-declaration quantifier order separately from finite sharing.

## Independent reading and outside client

A fresh reader compared the [original problem](https://tlca.di.unito.it/opltlca/opltlcasu19.html) with a clean archive of [75b99d2](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/75b99d2db90402b4b465749098de5fb03f5e6edb). The reader added the single application-middle module from [3227ee1](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/3227ee172c98368ffd77ac78fd04e34d8e5155c1) and compared the claims in [84709c4](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/84709c40d59c96cbcd651cb0ebc128b27e8fc94e). The targeted clean Lean build passed 151 jobs, including the new modules. The reader ran the earlier archive's 1,500-entry kernel audit and checked the new theorems' axiom sets separately. The integrated audit below covers all 1,574 entries.

The reader located the exact common domain at the two lookups in one application leaf. They verified the single-caller projection chooses both replacements before all templates, and that the concrete common type T→T has no proper F₁ representative. They also checked the free-selector counterexample, both inhabited two-call examples and the unary-kind assumptions of the fixed declaration. Their outside program uses U in an empty context and a free type variable in a second caller's context. One closed declaration serves both. They found no gap in C096–C099. [Replayable outside clients](2026-12-10-application-client.lean)

To run the two quantifier-order checks after the package build, run `lake env lean ../reviews/2026-12-10-application-client.lean` from `formal/`.

## Clean verification

The integrator ran `python3.12 scripts/reproduce.py --formal --output <new-directory>` at [84709c4](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/84709c40d59c96cbcd651cb0ebc128b27e8fc94e). The clean checkout passed all 36 infrastructure tests. Lean 4.33.1 built the package, checked the declared axiom allowances and replayed all 1,574 audited declarations in the kernel. The audit includes 74 new entries. The experiment runner reported `NOT_RUN` with no runnable experiment. These results rely on proof replay.

## Scope

The complete program rule assumes the supplier reduces through single-use contractions and that the rest of the client trace has the required first-order premises. The factorization theorem assumes an explicit unary dependency shared by both sides. Extracting such a dependency or a different valid common declaration from an arbitrary source is still open. The 1993 announcement supplies no verified occurrence predicate to remove either assumption. [Remaining question](../research/questions/Q089.md) · [Primary-source audit](../sources/ghr93.md)
