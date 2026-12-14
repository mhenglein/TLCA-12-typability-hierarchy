# Review of separating commuting substitutions in System F

[Article](../output/pdf/disjoint-actions.pdf) · [LaTeX](../paper/disjoint-actions.tex) · [C322](../research/claims/C322.md) · [C323](../research/claims/C323.md) · [C324](../research/claims/C324.md) · [C325](../research/claims/C325.md) · [C326](../research/claims/C326.md) · [C327](../research/claims/C327.md) · [#298](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/298) · [#288](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/288)

## Independent readings

An independent AI reader examined the Lean proofs and their mathematical meaning. This was static adversarial review.

* [Closure and a fixed witness](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/8a5a073189b496d1b06fa56544b1bb4eef170cfd). The failure of the two single-block strategies and the intermediate criterion concerns one choice of declarations. The same term admits a receiving-only solution.
* [Tree factorization](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ecfa9940a446be24f69658c207c5b08acdae4dba). The reader found no blocker in the proof. The reader challenged the preliminary argument using a quotient graph, including finiteness and the treatment of paths through mixed parts. We kept the [working note](../notes/2026-12-14-partial-closure.md) with a correction at the top. The actual proof passes an equality of powers to descendants at fixed addresses. It uses two independent times and a strictly decreasing distance at each return to a failing variable. It does not require a finite quotient graph.
* [Typed bridge, implications and optimality](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ca13904b7e65ae67dfc015195743a58d0b5dabe0). The reader checked binders, empty contexts, the restriction of conversion to scoped normal forms, duplicate names, infinite sets, both directions of retyping and the minimum even against partial tests. One-step action agreement is needed only for the leaves of the images under f. Names that occur solely in the other images can be replaced throughout by the same closed type. No closure of that support under iteration is claimed. The reader found no soundness defect. We made explicit at each entry point that every parameter of the common context has kind ★ in the extension to higher local orders. Fitting substitutions alone would give too weak a hypothesis.

An independent AI reader assessed the [manuscript](../paper/disjoint-actions.tex) before consulting Lean. The first reading at `107b9dbaf0b2b1f4ce10dabca9f5bef296c8fb26de2d0275385151d6e9050133` found the proof coherent and requested more precision. We specified the kind of each parameter, commutation on proper types and the kind and order requirements in the two-block example. In the tree proof we now identify the first address explicitly, explain the later visit by substitution, distinguish the two time conventions and give an explicit maximum for the threshold. We checked the suggested source-representation link. It already pointed to [onto](../bridge/TLCA12/SpanTestSource.lean#L53). The reader rechecked the revised source at the final hash below. The comparison with the formal dependencies covered delayed powers, the cut and shift equations, finite support, the hypotheses on all three substitutions in the example, and both directions of the implications and minimum-test results. The reader found no blocking mathematical or scope issue.

A third independent AI reader checked the revised passages on the scope, power argument, time convention, finite maximum, two-block hypotheses and source link. That check also passed. The paper defines a type as a constructor of kind ★. The uniqueness of shifts requires exactly one sign, since a periodic tree can have both.

The readers were independent of the authoring agent. These checks do not amount to external human peer review. Peng proved the unrestricted collapse and endomorphism separation. This work uses his formalization. The new equivalence concerns retyping at a fixed order, with the full variable judgement at every link. It leaves arbitrary higher-kinded actions open. We make no claim of priority over the wider literature on unification.

## Verification

We used Lean 4.36.0 and [Peng's development](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). All 48 new modules passed serial compilation with warnings as errors using compiled dependencies. Both audits on the clean [proof commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ca13904b7e65ae67dfc015195743a58d0b5dabe0) cover all 210 public theorems in these modules. The reports contain only `propext`, `Classical.choice` and `Quot.sound`. Some older files emit deprecation warnings. The new proofs have none.

| Command | Roots | Declarations | Fresh Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 1,300 | 9,841 | PASS | `193a12d5249c7f549d1ac7308dadf7bec3a85cc051941504f55cf841bd6df434` |
| `python3 bridge/check.py --consequences` | 1,551 | 13,894 | PASS | `4d65e526d8452b35d9c81101f5e6527cb314078c8b4f566c4542a77a0b501285` |

## Publication

Run `python3 paper/build.py --check` with the [paper dependencies](../paper/README.md). Tectonic 0.17.0 built all 25 articles from clean extracted sources and reproduced the PDFs. The 24 earlier PDFs agree byte for byte with [44d860a](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/44d860a3c81eb4c858ecee5214a7cdd0d3b501c2). An older minor underfull line in the bibliography of repeatable-circuits remains. The new article built without warnings. We checked all 28 archive entries against the editable files, rendered and inspected all ten pages, checked the 44 URLs and verified the anchors in 25 public Lean files.

| Artifact | SHA-256 |
|---|---|
| [Source](../paper/disjoint-actions.tex) | `b2cc2b5650a9a22188faa8f0314dddafd0f2426e1d96123a33fcba8df2bc7eff` |
| [PDF](../output/pdf/disjoint-actions.pdf) | `318f52d8e342de29cfb2a31f04c17197b3c276e99e95d87bfac97f0472dfeae4` |
| [All sources](../output/latex/tlca12-sources.zip) | `4808e3d43576df9edfb39b71929a32f1bc409b7b5e9da77699f5b74a03b62ffc` |
