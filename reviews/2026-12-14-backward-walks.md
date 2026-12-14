# Review of ordinary sharing on infinite networks

[Article](../output/pdf/backward-walks.pdf) · [LaTeX](../paper/backward-walks.tex) · [C317](../research/claims/C317.md) · [C318](../research/claims/C318.md) · [C319](../research/claims/C319.md) · [C320](../research/claims/C320.md) · [C321](../research/claims/C321.md) · [#295](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/295)

## Independent readings

An independent AI reader examined the new Lean proofs and their imported definitions at these revisions. This was static adversarial review. The reader found no blocking issue.

1. [Counts](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/d0a6b99d04d96ec2937a132f8593988921ac10d2), [terms and selections](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/5f52fb51e0f99a94cf5fc76d33ec2d8dbc2727ef) and [branching](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/789b2efea49d04759b1246d97685f14d949f428c). Checked independent residuals and their counts, finite receiving range, the direction of the signed inequalities, sources, loops, unused ports, the use of local finite orders for unbounded typings and addition of constants before taking minima.
2. [Comb](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/16e373c7244ccfe5f65967a12496985336a5b2b9) and [backward walks](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/7b6acf811a8532a6fd9a19606192f620ddd05b4d). Checked the second client of a row port, least selected turn including the empty case, unbounded gains with negative steps, consistency at revisits and the newly public minimum lemma. The reader emphasized that the failure of scheduling on the comb does not settle arbitrary labellings.
3. [Free uses](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/7ae1313d120fc70bf401ef7643c6733c954b632f). Checked positions under binders, repeated occurrences of a retained port, out-of-scope lookups, renaming in both directions, the finite-client or single-port alternative and preservation of every comparison. We clarified the hypotheses in the working note. A predicate at fixed order must follow from literal solvability and imply full variable solvability. The receiving words must have finite range. No such predicate is assumed to be invariant under reindexing.

The new tests concern retyping at fixed order. They leave the full infinite case of #295 and the order descent question in #260 open. We make no claim of priority for the elementary graph or trace facts. Peng proved the collapse and the endomorphism separation. The proofs build on his formalization and the project's [two-walk test](../research/claims/C309.md).

An independent AI reader read the manuscript before consulting Lean or previous reviews. The reader checked the definitions, gain and selection tests, use of unbounded ordinary derivations, repeated and unused ports, transfers under renaming and scope of the comb example. The initial source at `bee2e24963b8c08943ee00563175317c5f36cd19664e0c1c47ab632a73fc0aeb` passed mathematical review. We adopted the six wording suggestions. The abstract now names the graph of free uses, the chain example gives both words, both predicate bounds specify the same order, the selected turn has an explicit vertex, the remaining comb question names both judgements, and the scope statement refers to infinite wirings. The reader checked the revised source at the final hash below and found no remaining defect. The readers were independent of the authoring agent. These checks do not amount to external human peer review.

## Verification

We used Lean 4.36.0 and [Peng's development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). All 22 new modules passed serial compilation with warnings as errors using compiled dependencies. Both audits on the clean [proof commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/4686af3d9c6193d30a85f37f7eeef7f94b657525) included every one of the 75 public theorems in these modules. The reports contain only `propext`, `Classical.choice` and `Quot.sound`. Some older files emit deprecation warnings. The new proofs have none.

| Command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 1,090 | 9,225 | PASS | `79b6363ee296d7bbb1a39146c06f72caf9d6aee6e6403891c4c0b4efcf53f57c` |
| `python3 bridge/check.py --consequences` | 1,341 | 13,339 | PASS | `7b63ebb3e5bdaa681d931f999625321157d89becec3ec853c359599f737ad987` |

## Publication

Run `python3 paper/build.py --check` with the [paper dependencies](../paper/README.md). Tectonic 0.17.0 built all 24 articles from clean extracted sources and reproduced the PDFs. The 23 earlier PDFs agree byte for byte with [91c9918](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/91c9918875ae579776f9d917a2c9a8fec5a24a39). An older minor underfull line in the bibliography of repeatable-circuits remains. The new article built without warnings. We checked all 27 archive entries against the editable files, rendered and inspected all nine pages, checked the 41 URLs and verified the anchors in 29 public Lean files.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/backward-walks.tex) | `81daaed803bd8790861cef11f676e115d07253776ade3347090c7b0c969a5dc3` |
| [PDF](../output/pdf/backward-walks.pdf) | `ff081852d63e536fdc259ba2c83395809d2e26a3684c681100bb479a92b97fd2` |
| [All sources](../output/latex/tlca12-sources.zip) | `06379c1a5fd8621aa037457b7971b627fc2c1de7ac9cb25a5f71bdc2da9bde73` |
