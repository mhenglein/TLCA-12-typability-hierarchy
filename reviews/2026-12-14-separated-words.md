# Verification of bounded walks with separated words

[Claim C292](../research/claims/C292.md) · [Manuscript](../paper/separated-words.tex) · [Working note](../notes/2026-12-13-palette.md) · [#282](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/282)

## Independent static review of the Lean proofs

Two independent AI readers checked different parts of the construction. The authors ran the builds and kernel checks separately.

- The first reader checked the graph, parameter padding, closure and selection in [25f9637](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/25f963748ebecb155a0759303e4e3db2bba63e64). A zero-length route can exist with no colors, so the length equivalence is stated for positive lengths. Separation forces the same intermediate color. The cutoff permits enumerations with duplicates. Selection requires conversion only at proper types. The family lemma assumes the projections it needs. The detector construction supplies them.
- The same reader checked the group encoding and criterion at [63f9aa5](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/63f9aa5de586ed0075d445d23d9e41f0606e8321). Unused ports go to a separate sink, retain their comparisons and create no cycles. Spare fields, repeated input positions, empty sets, duplicate table entries and external definitions cause no gap. Faithful grouping transfers acyclicity in the direction used. The converse for descent comes from the long-walk obstruction.
- The second reader checked the selector, program, forward typing, joint range, inversion, execution, decoding and compiler at [f5b5db2](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f5b5db2f4d201f9b30058c2aa867213f230415a0). In particular, one substitution accounts for both components of the arrow. Subsequent generalizations close the two components together. On rechecking the schedule, the reader corrected an initial description of the graph. Its vertices are group and color **pairs**. The underlying graph on groups alone can have cycles.
- That reader then checked the uniform reduction, chain and shared-port example at [bc49178](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/bc4917851c9297de0347fa3b03935492de51d7ec). The ordinary term depends on the incidence data, grouping, labelling and schedule. It is independent of both ranks and of the assigned words. Separation is needed only on the target side of the transport. The fork refutes the necessity of acyclic grouping, which left the original graph test open at that stage. [C293](../research/claims/C293.md) now settles it.

Neither formal reader found a blocking defect. These were source readings, independent of the replay results.

## Manuscript reading

A third AI reader read the argument before checking the Lean statements. The reader matched the main theorem to `criterion`, `normalCriterion` and `bounded_iff`, and checked the threshold against the long-walk theorem. The reader also checked tuple inversion, selection, simultaneous opening, unused and repeated ports, and empty sets. A possible problem with the spare index was resolved by inspecting the designated index lookup and inverse renaming. No blocking issue remained.

We made the topological ordering hypothesis explicit, gave the index sets and spare fields of the group term, distinguished group types from vertex and port types in the notation and separated the test at function kind from conversion at proper types. The [shared-port article](../paper/shared-ports.tex) now records how far the conclusion extends without grouping. The single-term reduction still has the grouping hypothesis.

## Machine verification

The clean proof revision was [f6169eb](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f6169eb0b0e876595ee6c967656cb1782fcf4e65). We used Lean 4.36.0 with [Peng's pinned dependency](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). Starting with previously built earlier dependencies and no Palette module objects, we rebuilt all 18 Palette modules, Offsets and Replay serially with `-DwarningAsError=true`. We checked the package and invoked the repository's `check.replay` for the two inventories below. Each includes all 87 new public theorems. Both transitive axiom audits returned only `propext`, `Classical.choice` and `Quot.sound`.

| Reproduction command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 555 | 7,634 | PASS | `dbdc32ac55cbf3cc83ec9ae03c54ab48a6fba8a6d141d71aa4afa8558ff9767f` |
| `python3 bridge/check.py --consequences` | 806 | 11,802 | PASS | `05f292f593364135d2705cbc5373a6c3c399cdd2fd895a2d60afef018ad07889` |

## Publication checks

Two clean builds agreed on the nine-page PDF. We rendered and inspected every page and checked its 23 distinct external URLs, including the pinned declaration links. The [combined record](2026-12-14-shared-ports.md) gives the checks on the full source archive, all seventeen papers and the larger proof inventory.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/separated-words.tex) | `f60cf70817e283d75ce47ec203bf4dbf672e9d69990e97dd951072520cf67d4b` |
| [PDF](../output/pdf/separated-words.pdf) | `5389ce94dc39c3ce6f7ee3a543de5d870269e82b3f657eb535f0f468105ba642` |

Run `python3 paper/build.py --check` with the [paper dependencies](../paper/README.md). The criterion is for the full variable judgement. A prescribed action, literal equality and arbitrary overlap require separate arguments.
