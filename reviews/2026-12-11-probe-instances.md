# Review of the four independent type choices

The test starts with the exact raw subject of [C175](../research/claims/C175.md). The program variable z has type ∀X.X. The declaration of f is chosen once, before the two calls. Both constructor parameters have kind ★→★. The result type of N quantifies only over proper types. [Construction](../formal/FrontierResearch/Lowering/ProbeInstances.lean)

The [standalone client](2026-12-11-probe-instances.lean) checks two different closed requests with nonconvertible outputs. One ends at a universal, the other at an arrow. The receiver expects both in that order. A further example lets a unary type variable act on a bound proper type. The finite list repeats a type and includes the original P. The incompatible request Q lies outside the class even after allowing conversions.

From `formal`, run `lake build` and `lake env lean -t 0 ../reviews/2026-12-11-probe-instances.lean`. The independent replay and exact revision are recorded on [issue 153](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/153). The question about two requests with intervening universal binders remains open.
