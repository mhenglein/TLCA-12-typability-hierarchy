# Review of uniform word pairs and the two-step test

[Article](../output/pdf/word-pairs.pdf) · [Source](../paper/word-pairs.tex) · [Classification](../research/claims/C300.md) · [Counts](../research/claims/C301.md) · [Two-step test](../research/claims/C302.md) · [Sharing](../research/claims/C303.md) · [Interpolation](../research/claims/C304.md) · [#288](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/288) · [#290](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/290)

## Independent readings

Two independent AI readers performed static reviews of the formalization and mathematics. Neither wrote the proofs or article. The replay checks below were separate.

- The first reader checked the uniform construction at [a2675b4](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/a2675b48eeb763b57bcca0cf3ba32615075f20c0), then the six additional or changed files for the sharing and size theorems at [0c5b5c2](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/0c5b5c2b24730ac8983b642005749a5c5c32d8db). No blocking defect was found. The common prefix can affect both counters. The commuting roots require positive periods, with an identity hypothesis to use zero excess. The theorem for variable counts is a sufficient transfer. The equivalence requires uniform words. A height bounds walks ending at each vertex separately, including when there are infinitely many vertices. With no such heights, every vertex with unbounded incoming walk lengths has a predecessor of the same kind. The chosen predecessor forces a strict decrease of Peng's spine value in an ordinary assignment. The size lower bound counts open terms at vertices. The proof leaves the middle inclusion open.
- The second reader checked the 13 modules for [the test](../bridge/TLCA12/PairShapeProbeCriterion.lean) at [324b4ca](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/324b4cab3927230b99ca7f18052df9c0e16bf87e), unchanged in the audited proof. No blocking defect was found. The positions distinguish repeated slots. The two cuts follow e into s(f) and f into the final vertex. The projection argument uses no product-shaped assignment. Repeated vertices, unused ports and arbitrary dependence alphabets are covered. The finite receiving range suffices for the construction. The preimage proof checks commutation on variable images at every kind. The reader stressed that the labelling is uniform, while the solution witnesses may vary with the order.

A third independent AI reader read the paper before opening the proof and compared the statements with [the checked revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/0c5b5c2b24730ac8983b642005749a5c5c32d8db). The first reading used source SHA-256 `c17983a0dde8905dab0de5e22e8be847932803b5d3dd8a01395a3d1fb045395c`. The reader found no mathematical error. We clarified the class comparison, the sharp bound and the quantifiers on word pairs. We stated the exact fixed-pair criterion, allowed coincident vertices and repeated ports explicitly, and changed the type of the self-application abstraction to I with a delta subscript to avoid a notation collision. The shorter abstract distinguishes rejection without finiteness from the positive construction with finite receiving range. The same reader passed the final source below. The reader suggested that the abstract could use the formal class name for the receiving condition. The main text defines the class and the abstract keeps the plain wording.

## Verification

We used Lean 4.36.0 and [Peng's development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). The 29 new modules passed serial compilation with warnings as errors using compiled dependencies. Both audits on the clean [proof commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/0c5b5c2b24730ac8983b642005749a5c5c32d8db) included all 86 public theorems in these modules. The transitive reports contain only `propext`, `Classical.choice` and `Quot.sound`. Older files in the formal library emit deprecation warnings. The new proofs have none.

| Command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 838 | 8,456 | PASS | `27392173f952acb92db63700b7a184158e8813dc78a4547db6ac0fd15cb364c1` |
| `python3 bridge/check.py --consequences` | 1,089 | 12,587 | PASS | `5dadb3e8162c5841a86336fb490c60650faeff77e0f124bda63ce7afd9ce2160` |

## Publication

Run `python3 paper/build.py --check` with the [paper dependencies](../paper/README.md). Tectonic 0.17.0 built all 20 articles from clean extracted sources and reproduced the PDFs. The 19 earlier PDFs agree byte for byte with [40eb4da](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/40eb4da8fa02b0a5baa2c5498db9058ef6e9e7bd). An older minor underfull line in the bibliography of repeatable-circuits remains. The new article built without warnings. We checked all 23 archive entries against the editable files, rendered and inspected all ten pages, checked the new article's 44 external URLs and verified the anchors in 34 public Lean files.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/word-pairs.tex) | `3f71a3402171456ca6cdb02b9d95de99eac9ec8b203c9ad395f36756451a3c0a` |
| [PDF](../output/pdf/word-pairs.pdf) | `d48b83d4f4d75edd16633383afff941641027afee66fdb1939725c7dddd00cb9` |
| [All sources](../output/latex/tlca12-sources.zip) | `607699a452439bde37c295f945a2d754ed7c4111b9f859029f53ccd353171480` |
