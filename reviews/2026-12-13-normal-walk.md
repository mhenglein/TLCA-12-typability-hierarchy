# Independent checks of normal programs on closed walks

[Paper](../paper/finite-copies.tex) · [C286](../research/claims/C286.md) · [#272](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/272)

## Formal reading

A separate AI reader examined the eleven WalkNormal modules at [06b6378](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/06b6378d35a0a9403fac1c8bdc67cf822f45850b) and their inclusion in [a2487fa](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/a2487fa249beff6793522e500e5544a604156115). This was a read-only review, independent of the builds. No soundness defect was found.

- Application, pair and tuple inversion keep the arbitrary original type under generalization, instantiation and conversion. The tuple tail is renamed under the new head declaration.
- The substitution affects every free occurrence, including under binders. The whole field is acted on before the projections reduce. Repeated occurrences need no common intermediate type.
- Projections of variables are neutral. Substitution, Church pairing, tuple formation and inactive identities preserve normality in the stated construction.
- Selected slots are genuine occurrences. Supplier tags target live cells. The same action transports both endpoints along the lap.
- Ordinary sharing supplies the upper bound. A full variable-test solution yields a compatible arrow for Peng's witness. The program precedes the choice of intermediate predicate and the tested order.
- The reader checked empty tuples, zero-width fibres, repeated owners and ports. The sufficient hypothesis is a repeatable closed walk on the base, equivalently a successful selected circuit in some finite-copy expansion. No converse for the hierarchy or normal translation for arbitrary components follows.

## Mathematical reading

A different AI reader first read the manuscript with SHA-256 `6cc92e1a310d164b9b1fbfa307d5a323434838e6bcf744578cfe986f80804703` independently, then compared it to the formal statements. The reader confirmed the orientation of the two actions, slot incidence, active comparisons, normality, the order of quantifiers and the worked example. No mathematical defect was found.

In response the final text names the particular expansion in the walk proof, makes the recursion through the tuple tail explicit, spells out the identity substitution for the active body and shortens the discussion of the open questions. The annotated two-slot example expands the formal construction. The added section leaves the earlier theorem on arbitrary components with bindings intact. The paper separates the new result from Peng's collapse and strict endomorphism hierarchy.

## Verification

Proof head [a2487fa](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/a2487fa249beff6793522e500e5544a604156115) uses Lean 4.36.0 and [Peng's development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). Both modes check the eleven new modules with warnings as errors. All 40 added public theorems are included. The fresh checkout passed each named dependency audit and both kernel replays. The only axioms used are subsets of `propext`, `Classical.choice` and `Quot.sound`. Older dependencies emit some deprecation warnings outside the strict checks.

| Command | Theorems | Declarations | Lean and Nanoda | Fresh export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 280 | 6,301 | PASS | `3f763b0b4e4a6c27a8b97f58cea6a0e4927a98c8afb0a9ba1751c1aa42253ab1` |
| `python3 bridge/check.py --consequences` | 531 | 10,641 | PASS | `1e531778c4f2e22f8ff2a07a403e8cfa87d8b20bc5c9c11e9d2807d3876c9341` |

## Publication checks

The final source has SHA-256 `6d5aacb8d6fed1b0a29adeead7eff45278ca133cdb2b1cb14bad7faf0d2767e3`. Two clean builds with Tectonic 0.17.0 agree on the eight-page PDF, SHA-256 `b060e4fa13fbcdf700a4940c6c8df0296177711cf383f6847144fe7f6f32b90b`. All pages were rendered and inspected. Pages 1–6 match the reviewed draft visually and byte for byte as rendered pages. The shortened discussion puts the references together on the last page. All declaration links were checked against the pinned public files. The other eleven PDFs are unchanged. A minor underfull bibliography line in the earlier circuits article persists. The archive passes integrity and source comparisons for all fifteen entries.
