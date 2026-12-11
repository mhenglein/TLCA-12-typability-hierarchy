# Review of sharing, projection and actual conflicts

## Combining requests

In [C180](../research/claims/C180.md) the two quantifications over r live inside the outer arrow. The selector in `join_rows` is outside the entire arrow and so can change at each lookup. The [two outer prefixes](2026-12-11-probe-join.lean) begin at distinct kinds. The `reopen` proof renames the whole quantified declaration, opens it at the new variable and checks the resulting substitution at zero and successor indices. Removing an unused binder is valid only on the other side. An induction covers conversions in either request.

## Recovering actual types

The [source test](2026-12-11-probe-sharing.lean) uses a declaration with result H id under a quantifier at (★→★)→★. The test rules out first-order kinding for the declaration itself. Each of the two actual arguments for H applies its argument to a different closed type, making H id reduce to that type. The two results are not convertible. The first-order proof for [C181](../research/claims/C181.md) replaces the shared declaration, keeps the two types and also handles a list with a repeated entry. Extraction requires proper first-order endpoints. It does not infer first-order kinding of the source declaration.

## Failed lists and restored programs

The [negative control](2026-12-11-probe-families.lean) supplies typings for every member of [Q,Q,P] before using the obstruction. The first two entries alone can share a type. Uniqueness rules out the duplicate as the witness returned by `conflict`. For the positive check, `restored` constructs two independent typings of N, marks those copies in the reduct, and applies `restore` with the actual higher-order lookups. The trailing identity argument and original result are present in the conclusion. [C182](../research/claims/C182.md) does not turn one bad list into a counterexample.

From `formal`, run `lake build` and `lake env lean -t 0 ../reviews/2026-12-11-probe-NAME.lean` with NAME set to `join`, `sharing` and `families`. [Join evidence](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/156) · [Sharing evidence](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/152) · [Conflict evidence](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/157)
