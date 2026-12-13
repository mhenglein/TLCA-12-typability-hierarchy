# Independent checks of the short witnesses and size bound

[Paper](../paper/small-endomorphisms.tex) · [Statements and interval](../bridge/TLCA12/SmallCheck.lean) · [#250](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/250)

## Review scope

Two independent AI readers reviewed the manuscript (initial SHA-256 `41a2df109a45c813b705dc16b6098085b88fae82d97fa5eb06e8ffd6a2c2fc56`) before reading Lean, against the checkout at aa3d085. Neither wrote the proof, edited the files or ran the replays. The integrator checked the findings and the revised text against the cited declarations.

## Mathematical reading

The first reader reconstructed the counts and normal forms. The identity witness has five variables, four abstractions and four applications. The other counts are 16 and 8j + 18 for positive j. The reader checked extraction in [Scheme](../bridge/TLCA12/Scheme.lean), the two independent substitutions in [SmallIdentity](../bridge/TLCA12/SmallIdentity.lean), [rigidity](../bridge/TLCA12/SmallRigid.lean), the path inequality and the complete case split below eight. No mathematical contradiction emerged.

The revision makes the common type and order bounds explicit in the receiver argument. It explains why a System F domain path terminates in a variable. For the higher family it gives the exact context and substitution assumptions and the two tower inequalities used by Peng. The integrator compared these with `Negative.Calls.run`, `Calls.grow`, `Calls.impossible`, the definition of `Spine.tower` and the bound on iterated substitutions in Peng’s pinned sources.

## Formal reading and resolution of a concern

The second reader checked the existential type and kind context in `EndAt`, the order conditions in `Ranked`, `Con.Fits` and `KSub.Fits`, the receiver equivalence, the exact-order and node-count declarations, the lower bound and the export roots. This reader questioned whether the size-independent assertion for one leading binder followed from the restricted converse for a spine with **one inner binder**.

These are different cases. The first reader identified [neutral_endAt_zero](../bridge/TLCA12/MinBound.lean#L209). It assumes only closure, normality and that the body below the first binder is not an abstraction. The integrator checked that this specific result is among the 28 replayed roots. The revised text now states all three hypotheses and links it directly. No restriction on the arguments of the neutral head is needed. In the separate [spine converse](../bridge/TLCA12/MinBound.lean#L291), the arguments must themselves be neutral, normal and scoped without the outer binder. Those hypotheses remain in the paper.

The initially missing review link now points here. The integrator checked the exported kernel results below independently of the readers and inspected the typeset article.

## Formal evidence

The proof revision is [fc83c2d](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/fc83c2d4c59e339bafce04a3abde60bdceb71987). The journal merge at aa3d085 changed no files under `bridge/`. The subsequent edit to [the bridge guide](../bridge/README.md) replaces obsolete page numbers by names of the examples. The theorem sources, import list, checker, package manifest and proof dependencies match the audited tree.

The integrator checked the clean revision with Lean 4.36.0 and Peng’s upstream revision `2225cccf2680b0c17fd527a4fefc0938a7318b00`. Each command checked root dependencies and a fresh export. The default Lean kernel and Nanoda accepted both exports. The only reported axioms across the roots were `propext`, `Classical.choice` and `Quot.sound`.

| Command | Roots | Declarations | Export SHA-256 |
| --- | ---: | ---: | --- |
| `python3 bridge/check.py --small` | 28 | 2,576 | `9c4ac5f730fe8e617b3296703b94a65b3dca2e7387e3174762befdc19b00786e` |
| `python3 bridge/check.py --consequences` | 323 | 9,853 | `e88ae9fd2397b9e2e5673f8e8eaf7981ffcec8cc8ac3b43de9d929645146bd0d` |

The lower bound requires closed normal terms. There is no check here for all sizes through twelve, arbitrary terms containing redexes, or a matching lower bound for every jump.
