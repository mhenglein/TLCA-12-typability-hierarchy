# Review of pairs of walks and ordinary sharing

[Article](../output/pdf/walk-pairs.pdf) · [Source](../paper/walk-pairs.tex) · [C309](../research/claims/C309.md) · [C310](../research/claims/C310.md) · [C311](../research/claims/C311.md) · [C312](../research/claims/C312.md) · [#293](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/293)

## Independent readings

One independent AI reader examined the [ten test modules](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/69fe5db3314a63b277f3b1556d8bfda2762c1b38) and [nine further modules](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/a02adc10c4180adb4c9ba98e15e70a4878b85ea5) in two stages. All 19 proof files agree with the audited tree. This was static adversarial review. The build and kernel checks below are separate.

The reader found no blocking error or counterexample. The first reading checked the reversal of histories, the inactive coordinates, one predecessor at shared slots, cancellation, independence of the raw program from the assigned words and rejection without any assumed product type. It confirmed the common-target assumption and the receiving-range requirement on the positive typing. The second checked the local quantifiers of both conditions, self-pairs, finite intersections, the support of generators, local maxima of orders, erasure to empty words, intermediate predicates and the uniform wiring criterion. The last criterion quantifies over all assignments. The case of one assignment with unbounded shortest endings on an infinite graph remains unresolved in general.

A second independent AI reader first read the manuscript without Lean, then compared it with the declarations on the proof commit. That reading found no false implication or missing case, including two histories through a common input. The draft left the order quantifiers ambiguous and compressed several arguments. We separated the fixed-order and unrestricted conclusions, isolated the finite join lemma, explained the inverse ports and both endpoints, wrote out the one-letter assignment and balance inequality, and specified the finite receiving range in the comparison. We also corrected the join argument to choose the earliest shared letter in the first remainder. If it were initial on both sides, it would extend the longest cancelled prefix.

The reader checked the revisions at the source hash below and confirmed their fidelity. The paper describes the inverse ports actually needed. Lean allocates an inverse copy for every port and gives the unused copies empty receiving words. The reviews were independent of the authoring agent. They were neither external human review nor a second kernel implementation.

## Verification

We used Lean 4.36.0 and [Peng's development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). All 19 new modules passed serial compilation with warnings as errors using compiled dependencies. Both audits on the clean [proof commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/1d1de5c87e7efc76768bbcd9a2e5cc88736d71fa) included every one of the 56 public theorems in these modules. The reports contain only `propext`, `Classical.choice` and `Quot.sound`. Some older files emit deprecation warnings. The new proofs have none.

| Command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 975 | 8,816 | PASS | `f8360dffc366361e1ea256f4673758ec16cd5a8605649d385a56c9a666a7e40f` |
| `python3 bridge/check.py --consequences` | 1,226 | 12,946 | PASS | `3f2312f1f9b95cc5a82d3de08d07d73d3efe637246365ff75df7254221a87b68` |

## Publication

Run `python3 paper/build.py --check` with the [paper dependencies](../paper/README.md). Tectonic 0.17.0 built all 22 articles from clean extracted sources and reproduced the PDFs. The 21 earlier PDFs agree byte for byte with [805238c](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/805238cf48cf995d3df7749d15fcf21557c8cade). An older minor underfull line in the bibliography of repeatable-circuits remains. The new article built without warnings. We checked all 25 archive entries against the editable files, rendered and inspected all nine pages, checked the 45 URLs and verified the anchors in 27 public Lean files.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/walk-pairs.tex) | `5671171d9dfa75266e38b56a5bc5b8378da57af73d13e517acf2f41bad70e712` |
| [PDF](../output/pdf/walk-pairs.pdf) | `a201aae58e3b314c396d904d272cb3dc61720b2bb2a3cdd0d435b6cca06a2c63` |
| [All sources](../output/latex/tlca12-sources.zip) | `fff9eabeb053297be44fbbfde6f6f0ef543e5b12ee052e2149885bc0f519efaf` |
