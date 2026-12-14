# Shared inputs and bounded walks

[Claim C293](../research/claims/C293.md) · [Shared ports](../paper/shared-ports.tex) · [Earlier reduction](2026-12-14-separated-words.md) · [#282](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/282)

## Independent reading of the formal proof

An independent AI reader examined the thirteen modules and fifty public theorems at [dfbcb96](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/dfbcb9627aa42b0a0742669d0afb2c15f828ae35). The reading included the formal definitions of the graph, the variable comparison and the relevant dependencies in Peng’s interpretation. The same reader checked the six theorems of the two-vertex example at [c83f9d5](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/c83f9d5811896f08d52af77cc5870efff46e8e74). The thirteen modules did not change.

- The universal statement quantifies over all partial labellings with a solution at any finite order. The total normal variant only restricts labellings. Transfer requires separation at the target. The source need not be separated.
- The positive equations use predecessors of each vertex and color pair. The tests use successors. A repeated slot creates another request even when it adds no new dependency for cycle detection. All its requests and those of every other user contribute to the same port. Unused ports retain their variable comparisons without adding edges.
- Gluing recovers the original environments, points and tests on the selected faces. The finite reading respects private binders and the support bound on the free coordinates.
- The two-vertex example has a loop in the ordinary graph and in every grouping. Its three edges in the graph on vertex and color pairs strictly increase the level. The compatible case uses two traversals. The general obstruction quantifies over feasible walks of every length and imposes no fixed circuit.

No blocking error was reported. This was a static reading. The authors ran the builds, axiom audits and kernel checks separately.

## Independent reading of the article

A separate AI reader read the paper first and then compared the theorem, the two passes, the cyclic case and the fork with the formal statements. The reader found no contradiction and asked for four clarifications.

1. The empty-color case in the selector formula was ambiguous. There are no ports in this case. The generic types and identity action suffice.
2. At each junction the carried word extends both endpoint words, which forces the same color by separation. Only a cycle on pairs directly gives the stated obstruction.
3. A dependent projection detects a mismatch before either projected word ends. Appending a suffix preserves the matched prefix.
4. Under the all-left assignment any remaining free coordinate reads left. Conversion at the ends of a link uses the two respective face maps.

The revised text also fixes the send and receive colors through a change of code, specifies the empty join and repeated slots, names the kind of a proper type and makes the absence of eta conversion explicit. Direct links identify both parts of the obstruction proof. The same reader checked the final source identified below, including the shorter comparison section, and confirmed that the findings were resolved.

## Machine verification

The combined proof revision was [335a0a3](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/335a0a33f10696098322315c43e59bc1107a6264). We used Lean 4.36.0 with [Peng's pinned library](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). We rebuilt the new modules serially with warnings treated as errors, reusing earlier compiled dependencies. The two audits cover all 56 new public Faces theorems and all 87 Palette theorems. Both transitive axiom checks found only `propext`, `Classical.choice` and `Quot.sound`. The clean checkout passed both direct calls to the repository replay code and the commands below. Each pair of fresh exports had the same digest.

| Command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 611 | 7,794 | PASS | `817ccde45e6073c29bcf9ccd48c7f39976a4cca21d6c4f6104f9d5717107e395` |
| `python3 bridge/check.py --consequences` | 862 | 11,959 | PASS | `913e987378a6221b031b3f83794d2fc005a6cf0290fe1f345d185dfd0ee1b696` |

## Publication checks

Run `python3 paper/build.py --check` with the [documented dependencies](../paper/README.md). Tectonic 0.17.0 reproduced all seventeen PDFs and the source ZIP from clean build directories. All fifteen earlier PDFs match [314622d](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/314622d663725aea20ae35dc89c8cc483580fd12) byte for byte. An earlier minor underfull bibliography line in repeatable-circuits remains. The twenty entries of the extracted archive match their sources in `paper/`.

We rendered and inspected the eight pages of shared-ports and nine of separated-words. The two new PDFs have 27 and 23 external URLs respectively, 44 distinct in all. We checked the four external sources and the public pinned files, including declaration anchors in 27 revision and file pairs. Both papers keep Peng's priority for collapse and endomorphism separation. Neither settles the general bounded-walk question for overlapping words or proposes a decision procedure for individual labellings.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/shared-ports.tex) | `7f518824e383cd7e56e5d1f187b8ff016b7873b6bb04de58f720e8e510956c09` |
| [PDF](../output/pdf/shared-ports.pdf) | `98d8b7da134569ad5dc55bbfcce96070a8b42e4320d0d76ec8a8dcac08ce7646` |
| [Standalone archive](../output/latex/tlca12-sources.zip) | `e24ab5f90447e3dc8aa283ec4b4311eae0374073c793d242c19ba87ef46c3954` |
