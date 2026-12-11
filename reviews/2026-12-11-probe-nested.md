# Review of the nested case

The [test](2026-12-11-probe-nested.lean) constructs an actual marked typing. It keeps the inner N under y by shifting its free term index. The outer request T has no internal quantifiers. The inner one is Q with one ordinary kind in each internal list. The client proves that the original list [T,Q] has no common declaration before invoking restoration. Thus the result cannot follow just by reusing those requests. The last argument I and result ∀X.X→X are present on both sides.

[The proof](../formal/FrontierResearch/Lowering/ProbeNested.lean) chooses the shared list first, the closed requests next and the declaration last. Each local proof can use any extra prefix on either side of its own block. Both children receive the same combined list, including under term and type binders. The transport theorem is quantified over the later environment and body. This permits a call inside another argument, beyond independently chosen lambdas.

The syntactic test accepts the direct argument of a free head. The controls reject a bare variable, a local receiver and a nonlambda first argument. The converse implication permits new free declarations. Excluding a critical call does not exclude a larger noncritical term containing some earlier failure.

From `formal`, run `lake build` and `lake env lean -t 0 ../reviews/2026-12-11-probe-nested.lean`. [Integration evidence](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/161)
