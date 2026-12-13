# Independent review of separate type checks

Two independent readers recorded their first reading of the [manuscript](../paper/substitution-networks.tex) before consulting Lean. Neither wrote the proof or ran the replays. They checked the [proof sources](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/fe9ab79bf7a947bf1354cfd937aeeb578b509673) at [the audit revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/e0313d3a29bf89c94991721b39890be7bc4e8bb6). The intervening commit adds replay support. The paper pins the individual proof links to the earlier source.

## First reading and tests

The mathematical reader asked which paths count, whether the counterexample really works at order zero and how the two implications on R are quantified. The formal reader identified three separate claims to compare with Lean, namely the tree equivalence, the theorem on intermediate requirements and the interpolation and cycle arguments.

- For distinct dependent letters a, b use the two one-letter paths. The mathematical reader checked that I = ∀X.X → X and H = I → I are inhabited, and Δ = λx.x x has H by instantiating its first x at I. One parameter P can deliver I and H respectively. A root x y typed from x at P → I and y at P can therefore receive two copies of Δ. The resulting loop is excluded by [Peng’s closed collapse and local head normalization](../bridge/TLCA12/OffsetLoop.lean).
- Both readers checked [specialization](../bridge/TLCA12/OffsetTree.lean), [arbitrary conflicting paths](../bridge/TLCA12/OffsetTreeBad.lean) and [the equivalences](../bridge/TLCA12/OffsetCut.lean). Empty families, the root path, repeated words and projections on a letter paired with itself are covered. The paper now quantifies over raw labels and allows the types to change.
- A reader questioned whether [gather](../bridge/TLCA12/OffsetPlan.lean) included the supplier continuation in each block. On reinspection, `Product.cat (Product.one ... e) (old e ...)` concatenates both pieces. Omitting the second would already fail on a chain. Page 5 now gives the induction invariant explicitly. The [parallel and deeper examples](../bridge/TLCA12/OffsetChecks.lean) test the difference between commutation, local checks and a shared schedule.
- The formal reader checked [the variable judgments](../bridge/TLCA12/Offset.lean) and [the criterion](../bridge/TLCA12/OffsetCriterion.lean). Repeated ports share a type. Unused ports also have a variable test. Only occurrences create dependencies. Both implications for R apply at every order to each labelling. The [one-root application](../bridge/TLCA12/OffsetPaths.lean) requires finite vertices and ports. Pages 4 and 6 now state these details.
- The readers checked the [two products on a cycle](../bridge/TLCA12/OffsetCycle.lean) and the [iteration hypotheses](../bridge/TLCA12/SchemeRun.lean). Contexts, argument and result may vary with length. Only the affine bound on depth and the quantifier budget are uniform. The paper states what the construction uses. The exact schedule criterion in [OffsetTrail](../bridge/TLCA12/OffsetTrail.lean) concerns the existence of words. It does not prove their necessity for ordinary retyping on all shared graphs.

Neither reader found a soundness error. The integrator checked the edits against the definitions. The claims concern Peng’s intrinsic Curry rules. The two-word decomposition used for the finite joins belongs to classical trace theory. See [the comparison and open gap](../notes/2026-12-13-offsets.md).

## Fresh verification

At clean revision `e0313d3a29bf89c94991721b39890be7bc4e8bb6`, the integrator ran both commands below with Lean 4.36.0 and upstream revision `2225cccf2680b0c17fd527a4fefc0938a7318b00`. All audited roots used at most `propext`, `Classical.choice` and `Quot.sound`. Lean and Nanoda accepted both fresh exports.

| Command | Roots | Declarations | Export SHA-256 |
| --- | ---: | ---: | --- |
| `python3 bridge/check.py --offsets` | 51 | 5,152 | `9dc59bebfb8dcadbfbe132c7ec54b3d0c8b72a620f3122b77289553255e4c95f` |
| `python3 bridge/check.py --consequences` | 274 | 9,397 | `5d5d377fef361f6170f6182bf91e600bbb14c1bc3823b56a177ed86588111777` |

Use `--receipt NEW_PATH` to keep a local receipt. The [bridge guide](../bridge/README.md) describes the older library dependency. The new modules passed strict compilation separately. The older library still has a deprecated lemma name under Lean 4.36.0.
