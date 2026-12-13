# Why higher-order types can disappear

[Read the four-page PDF](../output/pdf/why-higher-order-types-can-disappear.pdf). It is an explanatory companion to [Xuyang Peng’s paper](https://hexagonmath.org/pdf/2612.01358v1). Peng proved both central results. The authors of the local comparison use his [pinned development](../bridge/lake-manifest.json) through Lake.

## When types feed back

[The network paper](../output/pdf/when-types-feed-back.pdf) proves the classification of least orders for simultaneous judgments. [Build source](networks.py) · [Network proof](../bridge/TLCA12/NetworkSpectrum.lean). Use the same dependencies as below, substituting `paper/networks.py` for `paper/build.py`. The PDF links to the checked proof revision. The network replay runs with `python3 bridge/check.py --networks`.

## Further results

- [Where an arrow shape breaks a cycle](../output/pdf/arrow-shapes.pdf) treats partially specified type trees. [Source](interfaces.py) · [Criterion](../bridge/TLCA12/InterfaceCriterion.lean) · `python3 bridge/check.py --interfaces`
- [Which type names can stay fixed?](../output/pdf/keeping-type-names.pdf) retains distinct atoms. [Source](colors.py) · [Criterion](../bridge/TLCA12/ColorCriterion.lean) · `python3 bridge/check.py --colors`
- [The cost of lowering constructor order](../output/pdf/the-cost-of-lowering-order.pdf) compares unshared derivations and normal judgment height. [Source](cost.py) · [Proof size](../bridge/TLCA12/Cost.lean) · [Height](../bridge/TLCA12/Tower.lean) · `python3 bridge/check.py --cost` and `python3 bridge/check.py --height`

For these papers substitute the linked script for `paper/build.py` below. Each script checks its own page count, extracted text, link annotations and exact PDF bytes. The links identify specific code revisions. Use the [replay checker](../bridge/README.md) to verify the formal roots.

## Follow the companion argument

| Page | Mathematical question | What to inspect |
| --- | --- | --- |
| 1 | What stays fixed? | [Urzyczyn’s statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html), [lower and typable_iff](../bridge/TLCA12.lean), [projections](../bridge/TLCA12/Paper.lean) and [toBinary](../bridge/TLCA12/Saturated.lean). The example uses two free type names. The theorem gives a different derivation with just one. |
| 2 | Why can two uses share one type? | [whole_program and calls](../formal/FrontierResearch/Lowering/FiniteMixedClients.lean) check distinct source requests and the whole program. [client](../bridge/TLCA12/Paper.lean) gives the explicit choice of the one F₁ declaration. For the general proof see [Peng’s argument](../sources/peng26.md). |
| 3 | Why choose the prefix again? | [finalIdentity and repaired](../bridge/TLCA12/Last.lean) check the example. [Test, witness, boundary, collapse_iff](../formal/FrontierResearch/Lowering/LiveLast.lean) distinguish the class from the example. [FixedOperator](../formal/FrontierResearch/Lowering/FixedOperator.lean) supplies the converse reduction. |
| 4 | Can equal endpoints always survive? | [Boundary](../bridge/TLCA12/Boundary.lean) checks the local witness and judgments. [Peng’s Theorem 1.2](https://hexagonmath.org/pdf/2612.01358v1#page=2) proves the hierarchy. [C260](../research/claims/C260.md) records exactly which part we transport. |

## Rebuild and check

From the repository root with Python 3.12 and curl, run

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --check
```

Omit `--check` to write the PDF. The [source](build.py) includes the prose and layout. It verifies the SHA-256 of the [DejaVu 2.37 archive](https://github.com/dejavu-fonts/dejavu-fonts/releases/tag/version_2_37) before embedding font subsets. For an offline rebuild after package installation, pass `--fonts /path/to/dejavu-fonts-ttf-2.37.zip`. No system font is required.

The check compares the PDF bytes, verifies four pages, tests extracted text, checks local declaration anchors against the checkout and reads back the link annotations. It does not request every URL. The [Lean replay](../bridge/README.md) checks the statements separately. Choose `--consequences` to include every worked example.
