# Independent checks of C266 and C267

Two separate read-only reviewers each read the relevant PDF before inspecting Lean. Neither wrote the proof or ran builds. The integration checks below are separate. The papers subsequently moved to editable LaTeX under [#257](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/257).

## C266

The reader checked commit `4534fa308868b5082970ec02072a1c32101bb7e6`. The first reading identified the residual cycle test, external vertices and the gap at unpadded arrows. The formal reading checked that the construction distinguishes repeated and different variables by their slots, recovers actual variables by substitution, uses a uniform threshold for the network and reflects equality by variable inversion. The reader inspected the three [controls](../bridge/TLCA12/ColorTests.lean) and the missed-cycle argument and found no counterexample or proof gap.

The reader flagged scope risks. The criterion fixes literal marks and one optional implementation per vertex. It does not fix unknowns, allow arbitrary type equations or require all vertices to be defined. The revised paper distinguishes definitions at distinct marked vertices. The proof for several implementations at one *given* simple interface is separate.

## C267

The reader checked commit `c6fcb6fa43cd6d41ce20dfa9117f1fe80736fa24`. The paper’s variables agree with Lean under s = r+g+1 and j = r+g. The reader checked strict backward references, reuse, syntax and inference dependencies, both directions of adequacy, the two allocations per iteration, disjoint depth counts, and the unrestricted contexts in the lower bound. The reader found no blocking flaw.

The minimum is a consequence of well-ordering applied to the proved upper witness and universal lower bound. The paper now says so. The one-redex fact is [Tower.form](../bridge/TLCA12/Tower.lean), separate from [Shared.hierarchy](../bridge/TLCA12/Shared.lean). The earlier unshared paper and status needed cross-references to the new measure.

## Reproduction

Use Lean 4.36.0, the pinned upstream revision `2225cccf2680b0c17fd527a4fefc0938a7318b00` and [the checker](../bridge/README.md). Both runs below were on clean commits. Each build used warnings as errors. The per-root axiom audits stayed within `propext`, `Classical.choice` and `Quot.sound`. Both Lean and Nanoda accepted each fresh export.

| Mode | Clean commit | Roots | Declarations | Export SHA-256 |
| --- | --- | ---: | ---: | --- |
| `--colors` | `00e60c13029c3821f23cd54ec9d99bb24f436c04` | 26 | 4255 | `cdaf390d3746b3ed746491671aae195d297dc0143a72ced95f8c5d6d04a308f1` |
| `--shared` | `661dcd0f7c07e0fc2a645b86502b9dcd3a26893a` | 17 | 3991 | `0d373dcdfab2c3f0f8e5401cb9e3cf5d10951af2d0256dd5f62830cb33a7180e` |

The export hashes identify the submitted data on the recording machine. Recreate them with `python3 bridge/check.py MODE --receipt NEW_PATH`. Paper checks concern presentation and run separately.
