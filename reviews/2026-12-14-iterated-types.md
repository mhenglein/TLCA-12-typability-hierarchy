# Review of iterated types and substitution

[Article](../output/pdf/iterated-types.pdf) · [Source](../paper/iterated-types.tex) · [C313](../research/claims/C313.md) · [C314](../research/claims/C314.md) · [C315](../research/claims/C315.md) · [C316](../research/claims/C316.md) · [#288](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/288)

## Independent readings

An independent AI reader examined the Lean statements, proof terms and imported definitions in three stages. This was static adversarial review. The reader found no blocking issue in any stage.

1. [Seven modules](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f769004005947a25ade76ecbe0d13ec5dd592374) on the marked boundary. The review checked the direction of variable typing, the conversion past the supplying action, time indices, removal of outgoing edges, finite input lists, arbitrary labellings and the two-node obstruction. The reader pointed out that existence of the two-node witness alone did not establish minimality. We added the explicit [order-zero lower bound](../bridge/TLCA12/PairSplitMinimum.lean).
2. [Five further modules](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/02518fb2002bd3939d27271c48793de622a2ab8b) on the finite case, drops, least times, the count of entries and two observably different terms with the same declarations. The review confirmed the endpoints in the interval lemma and the disjointness of the counted pairs. The least times apply to the given comparisons. The count distinguishes vertices. It is independent of any claimed cost of translating an arbitrary proof.
3. [Six final modules](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/49a5da443f8703489f8757d0253d8d9f4234c727) including minimality and the supplier reduction. The reader checked the positive advance, the exponent one smaller on the receiving side, both conversions for an open type, the finite reduction for unused ports and the quantifiers in the equivalence. A single good witness suffices. A negative answer has to exclude all such witnesses. Neither separation nor equality of the two general classes follows.

A second independent AI reader assessed the article before comparing it with the formal statements. The reader found no false implication. The initial wording could obscure the fixed order of the three classes and the finite vertex assumption on the numerical bound. We added the order subscripts, specified both parameter contexts and the finite count, made the use of well-ordering explicit and fixed an anchor that the paper builder did not accept. The reader checked the revisions at the source hash below and found no remaining issue. These readings were independent of the authoring agent. They were not external human peer review.

## Verification

We used Lean 4.36.0 and [Peng's development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). All 18 new modules passed serial compilation with warnings as errors using compiled dependencies. Both audits on the clean [proof commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/34ddf4629b187d3ab7966ecaecb323ab7978fddf) included every one of the 40 public theorems in these modules. The reports contain only `propext`, `Classical.choice` and `Quot.sound`. Some older files emit deprecation warnings. The new proofs have none.

| Command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 1,015 | 8,936 | PASS | `292b7632ed3edaf9e0bafe86f83b226c7982f63c83e5e7fe0813fc62dcd9472b` |
| `python3 bridge/check.py --consequences` | 1,266 | 13,066 | PASS | `af475f49e405b1b6d57bfb0b56773d195e79ae78352de2f6ffea0a831c173af9` |

## Publication

Run `python3 paper/build.py --check` with the [paper dependencies](../paper/README.md). Tectonic 0.17.0 built all 23 articles from clean extracted sources and reproduced the PDFs. The 22 earlier PDFs agree byte for byte with [bb76cbb](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/bb76cbb60f1d84ac4ec328d91e1dc3e85daf954c). An older minor underfull line in the bibliography of repeatable-circuits remains. The new article built without warnings. We checked all 26 archive entries against the editable files, rendered and inspected all eight pages, checked the 41 URLs and verified the anchors in 22 public Lean files.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/iterated-types.tex) | `8c4c3b220c0e3199b0b613fabfc95230b49c7f542c1366b7f7cf6cda248ae7fd` |
| [PDF](../output/pdf/iterated-types.pdf) | `8cec49c763fa9d997aa87915ec6826929cdbda8cdf9b7bb7f98a43d871fe3df7` |
| [All sources](../output/latex/tlca12-sources.zip) | `3f3642e8a42478e0718829bf6685b1452a04ed22a61222982e026f7e6e273513` |
