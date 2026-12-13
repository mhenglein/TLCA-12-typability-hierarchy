# Editable LaTeX papers

These papers are part of the TLCA 12 typability hierarchy project. The companion explains [Xuyang Peng’s original results](https://hexagonmath.org/pdf/2612.01358v1) and the comparison with this repository’s definitions. The research notes build on his [pinned Lean proofs](../bridge/lake-manifest.json). The [research status](../STATE.md) states the exact scope and open problems.

| Paper | LaTeX | PDF | Lean replay |
| --- | --- | --- | --- |
| Why higher-order types can disappear | [Source](why-higher-order-types-can-disappear.tex) | [PDF](../output/pdf/why-higher-order-types-can-disappear.pdf) | `--consequences` |
| When types feed back | [Source](when-types-feed-back.tex) | [PDF](../output/pdf/when-types-feed-back.pdf) | `--networks` |
| Where an arrow shape breaks a cycle | [Source](arrow-shapes.tex) | [PDF](../output/pdf/arrow-shapes.pdf) | `--interfaces` |
| Which type names can stay fixed? | [Source](keeping-type-names.tex) | [PDF](../output/pdf/keeping-type-names.pdf) | `--colors` and `--atomic` |
| The cost of lowering constructor order | [Source](the-cost-of-lowering-order.tex) | [PDF](../output/pdf/the-cost-of-lowering-order.pdf) | `--cost` and `--height` |
| How much can sharing save? | [Source](sharing-proofs.tex) | [PDF](../output/pdf/sharing-proofs.pdf) | `--shared` |
| Which substitution paths preserve typability? | [Source](substitution-paths.tex) | [PDF](../output/pdf/substitution-paths.pdf) | `--schemes` |
| When do separate type checks compose? | [Source](substitution-networks.tex) | [PDF](../output/pdf/substitution-networks.pdf) | `--offsets` |

## Build all papers

Use Python 3.12, curl and [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) on your PATH. From the repository root run

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py
.venv/bin/python paper/build.py --check
```

Edit the LaTeX directly. [The shared style](tlca12.sty) defines the page layout. Equations and the table are native LaTeX. References are inline. No bibliography database, external figures or generated manuscript files are needed.

The [builder](build.py) compiles one manuscript at a time in a temporary directory. It extracts the checked [DejaVu 2.37 font archive](https://github.com/dejavu-fonts/dejavu-fonts/releases/tag/version_2_37) there. Tectonic fetches its TeX resources on the first run. To repeat offline with the Tectonic cache, append `--only-cached --fonts /path/to/dejavu-fonts-ttf-2.37.zip` to either build command. For direct editing in an independent TeX workspace, put the DejaVu Serif and Sans TTF families under `fonts/` next to the selected source and style file, then run `tectonic manuscript.tex` with the actual file name.

`--check` requires the regenerated PDFs to match the committed bytes. The builder checks the layout log, page titles and numbers, extracted text, ordered PDF link annotations and local proof paths. It checks declaration anchors against the checkout. It does not request every external URL. Run `python3 bridge/check.py` with a flag above for the separate [Lean and Nanoda checks](../bridge/README.md).

## Keeping the papers current

For each publication or update, commit editable LaTeX and its matching PDF together. Update the [main index](../README.md), proof references and research status, then check the public files on the default branch. Credit prior authors. Label working claims and open problems explicitly. [Publication record](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/257)

## Follow the companion argument

| Page | Mathematical question | What to inspect |
| --- | --- | --- |
| 1 | What stays fixed? | [Urzyczyn’s statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html), [lower and typable_iff](../bridge/TLCA12.lean), [projections](../bridge/TLCA12/Paper.lean) and [toBinary](../bridge/TLCA12/Saturated.lean). The example uses two free type names. The theorem gives a different derivation with just one. |
| 2 | Why can two uses share one type? | [whole_program and calls](../formal/FrontierResearch/Lowering/FiniteMixedClients.lean) check distinct source requests and the whole program. [client](../bridge/TLCA12/Paper.lean) gives the explicit choice of the one F₁ declaration. For the general proof see [Peng’s argument](../sources/peng26.md). |
| 3 | Why choose the prefix again? | [finalIdentity and repaired](../bridge/TLCA12/Last.lean) check the example. [Test, witness, boundary, collapse_iff](../formal/FrontierResearch/Lowering/LiveLast.lean) distinguish the class from the example. [FixedOperator](../formal/FrontierResearch/Lowering/FixedOperator.lean) supplies the converse reduction. |
| 4 | Can equal endpoints always survive? | [Boundary](../bridge/TLCA12/Boundary.lean) checks the local witness and judgments. [Peng’s Theorem 1.2](https://hexagonmath.org/pdf/2612.01358v1#page=2) proves the hierarchy. [C260](../research/claims/C260.md) records exactly which part we transport. |
