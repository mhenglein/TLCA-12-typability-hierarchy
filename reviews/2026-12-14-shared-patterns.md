# Review of shared arrow patterns

[Article](../output/pdf/shared-patterns.pdf) · [LaTeX](../paper/shared-patterns.tex) · [Working note](../notes/2026-12-14-shared-patterns.md) · [C328](../research/claims/C328.md) · [C329](../research/claims/C329.md) · [C330](../research/claims/C330.md) · [C331](../research/claims/C331.md) · [C332](../research/claims/C332.md) · [C333](../research/claims/C333.md) · [#300](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/300)

## Independent readings

Three AI readers worked independently of the authoring agent. The source reviews were static. The integration checks below supply the kernel evidence. These readings are separate from external human peer review.

* **Construction and small cases.** A reader first challenged the plan. A vertex can have infinitely many link shifts, choices of fork or stopping name could lose sharing, and the equations for the needed names might generate an infinite set of dependencies. The preliminary approach by retiming is unused. In the [construction and pattern proofs](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/4f2b23f019098dca8ba04a29376ea85f93149dec), the reader verified the threshold only covers shifts to vertices on returns. Cancellation identifies the corresponding children. Movement between linked positions preserves the chosen name, and the distance to the threshold decreases on repeated visits to a failing vertex. Finite restriction pads all other names with the same closed type. The reader also checked the level decrease, the same-sign special case, the two boundaries of the adjacent comparison, the one-name factor and the distinction between arrow inversion and fresh fillings. No outstanding blocker. This reading preceded the converse proofs.
* **Necessity, interpretation and bounds.** Another reader examined the [final proof sources](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/d01e1b4d04b8e20fb67dfa4e7bb39757686c9d95) against [the base](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f633e3442a72e17e0cf5ac782847324da5cacc04). The reader verified shift direction, cancellation only after normalization, height comparisons without monotonicity, and the use of C324 only after extracting finite first-order trees with binders and closed substitution images. Necessity needs no finite graph. Sufficiency uses an explicit enumeration. The reader checked order raising, the list correspondence, arrow inversion, collection for nonempty lists, and the separate minima for a list and a single variable use. The audit registration contains 181 public theorems across 51 modules. No soundness problem found. The pending review link seen during that reading now points here.
* **Article.** A third reader assessed the first draft, SHA-256 `1d8948daea637d93cca52db61f6bbc99ebd64560a6bb3a23e04f1b11c8e5a7d5`, before consulting Lean. The reader requested a clearer account of finiteness, the graph correspondence, the repeated-address argument, order-one reconstruction, termination, the finite restriction and the bare case. The revision spells out the graph induction and size contradiction, gives worked examples at levels and at a stopping boundary, and distinguishes the existential equivalence from inversion for given types.

Xuyang Peng proved the unrestricted collapse and the endomorphism separation. The graph test extends our disjoint-action work in a different direction. We compare explicitly with the weighted links, cycles and periods in [Oliart and Snyder](https://doi.org/10.1016/j.jsc.2003.03.002) and with [anchored semi-unification](https://doi.org/10.4230/LIPIcs.RTA.2013.271). No claim of priority for these methods is made. The result does not classify unrestricted retyping of arbitrary local programs. [#298](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/298) remains open at positive order. [#302](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/302) asks for an executable test. The experiments there play no role in these proofs.

## Verification

We used Lean 4.36.0 and [Peng's formalization](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). All 51 new modules passed serial Lean with `-j1 -DwarningAsError=true`. Both exports at [d01e1b4d04b8e20fb67dfa4e7bb39757686c9d95](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/d01e1b4d04b8e20fb67dfa4e7bb39757686c9d95) were built from a clean detached checkout, with one worker. The proof sources and audit targets have not changed since. In each receipt we checked the full list of 181 new public theorem names against the audited roots. The union of dependencies was exactly `propext`, `Classical.choice` and `Quot.sound`. No new axiom or placeholder was used. Imported older modules still have deprecation warnings.

| Command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 1,481 | 10,382 | PASS | `f072f04ee4d56687be28f72ff2d4d207e3409e728a8495bf8feaef8adbcaf35d` |
| `python3 bridge/check.py --consequences` | 1,732 | 14,434 | PASS | `2420019f3b34654d41f3f56862a9eea8a91cbfd6fa356ba3c031f768f71a7bbc` |

## Publication

Run `python3 paper/build.py --check` with the [paper dependencies](../paper/README.md). Tectonic 0.17.0 built all 26 manuscripts from clean extracted sources and reproduced all PDFs. The 25 earlier PDFs agree byte-for-byte with [the base](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f633e3442a72e17e0cf5ac782847324da5cacc04). The earlier bibliography line in `repeatable-circuits` still has an underfull box of badness 1394. The new paper has no such warning. It supersedes no prior manuscript. The historical note retains the abandoned approach by retiming and the example refuting an order bound that grows with every sign change.

All ten pages of the new paper were rendered and visually inspected. The final renderings agreed with the inspected ones. Of 29 distinct URLs, the five external references returned HTTP 200. We checked the other links against 18 public Lean files with exact line anchors and a public PDF by revision. All 29 archive entries agreed byte-for-byte with their sources.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/shared-patterns.tex) | `7bccfcafffbb00199579b934b2ec6350abc448ada5c3b0c8de8e9129e89f18d1` |
| [PDF](../output/pdf/shared-patterns.pdf) | `8f92691ae031b342ddfc603af78b3214b4dcd58634aaea3eb991c7771e20375c` |
| [All sources](../output/latex/tlca12-sources.zip) | `2e9f8f83b1af52d5d7776172d3cd02c0cb3d5bfa8b133b30cf7f3bced739e25f` |
