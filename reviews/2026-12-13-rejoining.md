# Independent review of the converse for shared suppliers

Two independent readers read the new proof in the [paper](../paper/substitution-networks.tex) before opening the Lean sources. They did not write these proofs or run the kernel replays. The proof revision is [e2f269c](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/e2f269cab699b5b188f4e764cf573bb4f20561cc). The audited revision [586ec4d](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/586ec4d4942fef481f022510d55a1bb2650c643d) adds the manuscript and PDF. Editorial changes following the review leave Lean and the audit roots unchanged.

## Mathematical reading

The reader tested a shared supplier. Let q supply u through the word ab. Two ports at v take u through a and b. These dependent letters give paths aab and bab with the common suffix ab. Their levels are 6 and 7, the level of ab is 4, and the empty word has level 0. With ceiling 7, K(aab) = F(X), K(bab) = X, K(ab) = F³(Y) and K(ε) = F⁷(I). Each of a and b sends its assigned slot to the same K(ab). The shared source returns g₃. Ordinary sharing would type g₃ g₃. This exercises the case that separate copies in a tree cannot establish.

The reader checked overlapping classes, the two level formulas, action and routing. The equal-length test needs the *whole* word R as a suffix. The paper now states that and explains merging the two exceptional tags. The [class proof](../bridge/TLCA12/RejoinClasses.lean) recovers the original tag when first letters agree.

## Formal reading

The second reader traced [the local conflict](../bridge/TLCA12/RejoinChoice.lean), [levels](../bridge/TLCA12/RejoinLevels.lean), [suffix table](../bridge/TLCA12/RejoinTable.lean), [action](../bridge/TLCA12/RejoinAction.lean), [routing and cut](../bridge/TLCA12/RejoinRoute.lean), [loop](../bridge/TLCA12/RejoinLoop.lean) and [quantifiers](../bridge/TLCA12/Rejoin.lean), including transitive definitions and the audit roots. Repeated and unused ports, empty paths, disconnected vertices and the acyclicity hypothesis matter. Both readers found no flaw in the proof.

The integrator checked both readings against the declarations. The lower implication in `descent` is **Exact → T**, stronger as a hypothesis on T than ordinary sharing → T. The literal test includes all local typings, order bounds, one shared action and equations at every port. The conclusion is ordinary sharing at the fixed positive order. The same-order equivalence on acyclic graphs also covers zero. We made these points explicit and updated [C274](../research/claims/C274.md). No general converse with arbitrary producing words is claimed.

## Verification

Clean checkout of 586ec4d, Lean 4.36.0 and Peng’s 2225cccf2680b0c17fd527a4fefc0938a7318b00. The integrator ran the following checks. Lean and Nanoda accepted each fresh export. The dependency audit found at most `propext`, `Classical.choice` and `Quot.sound`. See the [bridge guide](../bridge/README.md) for the older library dependency. Strict compilation passed for the new modules.

| Command | Roots | Declarations | Export SHA-256 |
| --- | ---: | ---: | --- |
| `python3 bridge/check.py --offsets` | 72 | 5,425 | `f5d412514cb4d19fcc9f359aa6e848ae7402901e326ee02576c36afc995e3a83` |
| `python3 bridge/check.py --consequences` | 295 | 9,616 | `e644722665d9a82f6442d9e02bed321ca766665621ec64b35fafc4296437a84d` |
