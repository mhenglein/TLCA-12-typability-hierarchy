# Review of dependent requests

The [client](2026-12-11-probe-realization.lean) spells out a result with both kinds ★ and ★→★, and puts a constructor from each copy of the prefix on a variable from the other copy. Swapping the two occurrences, silently treating either prefix as unused, or using only the first occurrence of a binder would lose that example. It separately checks P and Q, and restores a closed type-level redex.

In [the derivation](../formal/FrontierResearch/Lowering/ProbeRealization.lean), `read_decl` and `read_W` instantiate a single declaration. The kinding evidence in `OK` states which payloads see each binder. `up_lift` and `up_inst` keep the two copies distinct. `as_type` uses conversion reflection between two well-kinded first-order types. All constructors in the declaration are at most binary with proper-type arguments. The result concerns the identical raw subject and assumes z at ⊥. It does not take a typing of a reduct as a premise.

From `formal`, run `lake build` and `lake env lean -t 0 ../reviews/2026-12-11-probe-realization.lean`. See [issue 155](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/155) for revision and review evidence.
