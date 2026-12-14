# Review of walk tests and ordinary sharing

[Paper](../output/pdf/walk-tests.pdf) · [Source](../paper/walk-tests.tex) · [Family test](../research/claims/C305.md) · [Transfer](../research/claims/C306.md) · [Schedules](../research/claims/C307.md) · [Boundary](../research/claims/C308.md) · [#291](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/291)

## Independent readings

An independent AI reader reviewed the argument and Lean declarations in two stages. The reader inspected the [14 core modules](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/332f4e6ca0531b60f49f925a4024c806ec2b7751) and [ten further modules](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/77d6e9a46b4818bf791102665501951dd0164332). All 24 files were unchanged in the audited proof. This was a static review. The compilation and replay checks below were separate.

The reader found no blocking error or semantic counterexample. The checks included route direction, forward lists versus reversed histories, repeated and unused inputs, isolated vertices, loops and finite receiving range. Rejection does not require this finiteness. Transfer reverses inclusion of feasible nonempty lists even at different orders. The reader checked the counterexample with equal walk sets and the common-word proof including the least-prefix argument. With incoming lengths bounded per vertex, one distinct input port per list makes a longest route sufficient. With two ports the rejection proof uses no product-shape assumption. The review checked the combination with the two-node obstruction and the earlier finite sharing theorem. It leaves general transfer and order descent with the comparisons retained open.

A second independent AI reader read the article before consulting Lean. The first reading found an ambiguity in the quantifiers of the boundary theorem and a possible confusion between full lists and their prefixes. The paper now displays the quantifiers, gives the equality assumptions early and explains why only the full lists enter the final self-applications. An infeasible list can have a feasible prefix. We clarified the binary assignment, reverse storage and the earlier results used. The byline matches the existing articles.

The reader compared the revised source below with the same declarations and approved its fidelity and readability. No counterexample was found. The notation before Theorem 1.2 includes the alphabet and endpoint words in the assignment. Finite receiving range means that the words on the receiving side of (2) take only finitely many distinct values. The project credits Xuyang Peng for the original collapse and endomorphism hierarchy.

## Verification

We used Lean 4.36.0 and [Peng's development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). All 24 new modules passed serial compilation with warnings as errors using compiled dependencies. Both audits on the clean [proof commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/9b70994dd4d26df2803bf1d75f0ffbf1d2bd6e27) included every one of the 81 public theorems in these modules. The reports contain only `propext`, `Classical.choice` and `Quot.sound`. Some older files emit deprecation warnings. The new proofs have none.

| Command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 919 | 8,660 | PASS | `c317c49a5e97b436d9abe1669856646330c0330f94f8f8b8f8a8fd9d8d210e2f` |
| `python3 bridge/check.py --consequences` | 1,170 | 12,791 | PASS | `9f57cfc0973e9b6332e1396d2863ca0b3bc719d3d79405a46470d7a415714695` |

## Publication

Run `python3 paper/build.py --check` with the [paper dependencies](../paper/README.md). Tectonic 0.17.0 built all 21 articles from clean extracted sources and reproduced the PDFs. The 20 earlier PDFs agree byte for byte with [71b8e77](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/71b8e7733e522c170647a587bf32b9cbffdd2308). An older minor underfull line in the bibliography of repeatable-circuits remains. The new article built without warnings. We checked all 24 archive entries against the editable files, rendered and inspected all ten pages, checked the 51 external URLs and verified the anchors in 31 public Lean files.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/walk-tests.tex) | `d7934e2c8f6ebc313769eb50e289c69e7fb175140e6ae8f98e662b47f3fd76f4` |
| [PDF](../output/pdf/walk-tests.pdf) | `983568f4f1a68f3b29844c31fb6934440a9fa4ce2b05cd57b6add78a731790ac` |
| [All sources](../output/latex/tlca12-sources.zip) | `43ce7a280cdd77355b93469ee920ac9b6bd15fa953c0c73d4bc11073a658251e` |
