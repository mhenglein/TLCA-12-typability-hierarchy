# Verification of the two-stack reduction and the SMART example

[Controller reduction](../research/claims/C290.md) · [Counterexample](../research/claims/C291.md) · [Article](../paper/aperiodic.tex) · [Notes](../notes/2026-12-13-aperiodic.md) · [#280](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/280)

## Controller reduction

An independent AI reader performed a static adversarial audit of the six general modules at [f21da8c](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f21da8c8c066a6440ffa6607f4da574d38a30e06). No counterexample or soundness defect was found. The reader checked the following points.

- The dependence relation gives two separate stacks. The port words are opposite-side singletons. A two-lap witness compresses to compatible traces, whose projections admit a joint infinite fixed tape. Conversely a large enough finite window realizes the two laps of a periodic run, including the actual slot indices.
- The stationary simulation returns to an ordinary state from every temporary state. Existence of a positive period is preserved and reflected. No minimal-period or bijection theorem is required.
- The theorem with the hierarchy takes explicit exhaustive lists, decidable equality on symbols and states, and witnesses of nonemptiness. A list of observed configurations is used in the forward direction from periodicity. There is no need for a converse to this list lemma.

The ordinary use of [Theorem 4 of the preprint](https://www.ci2ma.udec.cl/pdf/pre-publicaciones2/2014/pp14-10.pdf) and encoding the standard Turing table as controller data are separate from the Lean reduction. In particular the audit does not certify a Lean statement about computability.

## Concrete example

A second independent AI reader checked the six SMART modules at [7587d29](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/7587d297458104aba80863146ce8010960e820b3). The reader compared [the transition function](../bridge/TLCA12/AperiodicSmart.lean) with Figure 1 of the preprint before reading review material. The encodings of p, q, d and b are respectively (true,true), (false,true), (true,false) and (false,false). All twelve moves, writes and successors matched.

The reader checked both [searches](../bridge/TLCA12/AperiodicSearch.lean), including the visit to the final zero. The [bound](../bridge/TLCA12/AperiodicZeros.lean) applies to finite leading blocks only. The [escape argument](../bridge/TLCA12/AperiodicEscape.lean) separately rules out the infinite tail where needed. The [network](../bridge/TLCA12/AperiodicExample.lean) has 12 vertices and 36 ports, with arity three at each vertex. The proof of all thresholds uses completeness independently of the proof excluding tours. The latter uses a positive period, including when the last index of the tour is zero. The reader found no blocking error. Reversibility is unnecessary. The configuration convention is relative to the head, on an infinite tape.

## Independent mathematical reading

A third AI reader read the manuscript first, then the original SMART preprint and the Lean construction. The reader checked the two-stack argument in both directions, the finite window, the stationary simulation, the transition table, the proof of growth and the scope of the undecidability corollary. The reader compared Theorems 1 and 4 of the preprint with our uses and checked the invocation of [C289](../research/claims/C289.md). No false implication was found.

The revision gives the ordinary state and transition explicitly, including what the return move reads. It removes an unnecessary uniqueness assertion, includes the case of mode P reading zero in the table and explains how to absorb extra zeros in the growth step. It also distinguishes the seed index from the slot counter and specifies decidability for the test on a given walk. Neither undecidability of descent nor undecidability of unbounded length follows from this reduction.

## Proof checks

The clean proof checkout was [88a6b29](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/88a6b29c691b700f7cbe02023c86eb409a510a54), with Lean 4.36.0, [Peng's pinned development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) and cached earlier dependencies. The twelve new modules were rebuilt. The audits include all 57 new public theorems. We check the selected files with warnings as errors, print transitive axioms and replay fresh exports using Lean and Nanoda. Both audits found only `propext`, `Classical.choice` and `Quot.sound`. Older imports outside the strict files emit deprecation warnings.

| Command | Roots | Declarations | Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 468 | 6,959 | PASS | `062b128f175dec71c8fd0deb3da851ebf8fd844f1a4b886f46301c89dc63c681` |
| `python3 bridge/check.py --consequences` | 719 | 11,248 | PASS | `53568b30ebabc7eef6b1d7ee97d8b95518236e4d4b50c6a3c58eef2ec6b81df5` |

## Publication

Two clean Tectonic 0.17.0 builds agreed on all fifteen PDFs and the standalone source archive. We rendered and visually inspected all seven pages of the revised article. The new PDF contains 24 distinct external URLs. We checked the pinned companion PDFs and 11 Lean files against the public revisions and read back the declaration anchors. All 18 ZIP entries match the editable sources. The fourteen earlier PDFs remain byte-identical, including the original reading copy. An earlier minor underfull line in the bibliography of repeatable-circuits remains.

| Artifact | SHA-256 |
|---|---|
| aperiodic.tex | `5081ced08581471dce5bc39ea6f5e0e1f457948d95092708b440134f990daefc` |
| aperiodic.pdf | `e3019119beca01d350561ce1bb4ec19ddaeca1ba95771d019d336df4e2db61c8` |
| Source archive | `dcbc04e9fd5f673c2dd8b035fde3f2e59b34f8db4417811305ad7acb6586899a` |
