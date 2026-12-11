# Independent review of monomorphic rigidity and the three-use witness

The reviewer built the rigidity module in an isolated archive at `99a615df571d42e6f2f910b4fd843ef505ee8d0e` with Lean 4.33.1. They separately built the collision witness at `9a08835002db2b0ed88859530774ceae068b5ef7`. The first archive also passed the then-current 1,671-declaration formal gate and kernel replay. The focused builds and clients checked the new declarations. [Core revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/99a615df571d42e6f2f910b4fd843ef505ee8d0e) · [Witness revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/9a08835002db2b0ed88859530774ceae068b5ef7)

The [independent client](2026-12-11-monomorphic-client.lean) tested nonempty ambient kind contexts, unreduced but monomorphic inputs, and constant behavior on later polymorphic inputs. It checked unapplied, applied and nested occurrences of the observed function and equal-size trees with different shapes. The main rigidity theorem used only `propext`, `Classical.choice` and `Quot.sound`.

The [witness client](2026-12-11-collision-client.lean) checked the original typing, an accepted caller, and a rejected lookup at a type the same raw projection inhabits in F₁. A negative lookup for that declaration leaves other typings possible. The audit covered closed monomorphic collision inputs. Arbitrary higher-order sources, and a same-term translation for them, remain open in [Q004](../research/questions/Q004.md).

To replay after `lake build`, run `lake env lean ../reviews/2026-12-11-monomorphic-client.lean` and `lake env lean ../reviews/2026-12-11-collision-client.lean` from `formal/`.
