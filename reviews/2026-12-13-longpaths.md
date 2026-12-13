# Checks for long walks and normal programs

[Claim](../research/claims/C289.md) · [Paper](../paper/long-walks.tex) · [Working note](../notes/2026-12-13-longpaths.md) · [#278](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/278)

## Independent formal reading

A separate AI reader inspected the first ten LongPath modules at [9e368c5](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/9e368c582ebb27b0e718875e5deb253d45abf319) and the additions at [ceee1ce](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ceee1ce35d0ac45db5c4849c90eea7b594605ace). This was a static reading. No soundness defect was found.

- The same list drives the actual slot route and the word replacements. Length is exact. There is no common starting word or designated endpoint. The two sets that must be finite for the hierarchy are the vertices and ports. Letter weights need no global bound.
- The restart lemma bounds the starting weight. The separate bound on taking words then controls all visits. Finiteness supplies uniform proof and word costs before the walk is chosen.
- The common domain is extracted once per visit. The orientation of the port test, weakening into a fresh context, transport of origins, successive squaring calls and use of the seed at the last edge agree with the stated substitution depth. The reader checked length one, empty routes, arbitrary endpoints, repeated vertices and slots, zero charges and order zero.
- The arithmetic in `growth` and `impossible` supplies the contradiction against a quadratic raw depth bound. The threshold uses the two implications for all intervening requirements. The size counts and the proof using repeated tours and exact-length truncation agree with the term and walk definitions.

## Replay

[Proof revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/e40089ee3a8444ef405569f0185b17fd74775d82). Clean checkout, Lean 4.36.0, [Peng's library](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00), cached earlier dependencies. All twelve modules were built and all 32 new public theorems included in both audits. Each check used strict Lean for the selected development, audited transitive axioms and replayed fresh exports using both Lean and Nanoda. The only axioms seen were `propext`, `Classical.choice` and `Quot.sound`. Older imports outside the strict modules emit deprecation warnings.

| Command | Roots | Declarations | Lean and Nanoda | Export SHA-256 |
|---|---:|---:|---|---|
| `python3 bridge/check.py --offsets` | 411 | 6,719 | PASS | `4016e8bce832776a5d321488b8abc7e4232994b577ed2fa0dea25e040109dae4` |
| `python3 bridge/check.py --consequences` | 662 | 11,013 | PASS | `425dd855790bd992d9ef72aba70d0272f7c8c46fd7c861c235768f5834c0fb3a` |

## Independent mathematical reading

A different AI reader assessed the paper for mathematical fidelity. The reader found no false claim or counterexample, and suggested seven clarifications. The final article defines a common right extension and spells out fitting and proper types, the scope of order-bounded substitutions and the use of capture-avoiding replacement. It separates fixed constants from length-dependent estimates and factors the quadratic before using exponential growth. Section 7 names Theorem 8.1 of the uniform-network paper for the converse. We checked the edits against Peng's `Rank.lean`, the definitions in [CostProof](../bridge/TLCA12/CostProof.lean) and [CostDomain](../bridge/TLCA12/CostDomain.lean), the [charged window](../bridge/TLCA12/LongPathOpen.lean), [growth](../bridge/TLCA12/LongPathGrowth.lean) and the cited [Theorem 8.1](../output/pdf/one-slot.pdf).

## Publication

Two clean Tectonic 0.17.0 builds agree on all fourteen PDFs and the standalone ZIP. We rendered and inspected all seven pages of the new paper. We checked the 26 URLs, comparing pinned companion PDFs and 11 Lean files against their public revisions and reading back the linked declarations. The thirteen earlier PDFs remain byte-identical. One earlier minor underfull bibliography line in repeatable-circuits remains. The seventeen archive entries match the sources.

| Artifact | SHA-256 |
|---|---|
| long-walks.tex | `8725c4ec2fe4eba9f31824cf40617549b7396225bef813521ccc8273a706c066` |
| long-walks.pdf | `5df9069047021b940d47af1992379b4a6487646161ad6d89bb0156f77156ac5d` |
| Source archive | `61ea437a8e714ba4ab07aac2e1bfc92c4c7878c28b2d3604edbb2519b65e2062` |
