# Check TLCA #12

[The theorem](TLCA12.lean) uses the original [Fω](../formal/FrontierResearch/Problem5/Omega.lean) and [F₁](../formal/FrontierResearch/Problem5/F1.lean) predicates. It imports Xuyang Peng’s [Lean proof of Theorem 1.1](https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/FomegaCollapse.lean) at a [fixed commit](lakefile.toml). Lake downloads the dependency into its ignored package directory. No copy of the external sources is distributed here.

## Run

Use Python 3.11 or later, Git and Lean 4.36.0. With Elan, the nested [toolchain file](lean-toolchain) selects the version. With a standalone installation, put its `bin` on PATH. From the repository root run

```sh
python3 bridge/check.py
```

The first build needs network access to GitHub. [The script](check.py) builds with warnings treated as errors, checks the dependency revision and clean source, lists axiom dependencies and exports the named results with their dependencies. Lean’s `leanchecker` and Nanoda check the same export. [Nanoda](nanoda.json) rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Look for the final kernel acceptance and zero errors from Nanoda.

To also check the consequences for earlier reductions, including #224 and the explicit order-two example in #4, run

```sh
python3 bridge/check.py --consequences
```

This includes the core check in the larger export. Some older modules use names deprecated after 4.33.1. The optional build allows warnings in those imports and checks the new corollaries with warnings treated as errors. The [original project](../formal/README.md) has its own 4.33.1 audit. That audit and its CI workflow do not check this separate package.

## Read the proof

| Step | What to inspect |
| --- | --- |
| Keep the term | [Basic](TLCA12/Basic.lean) proves `read_encode` by induction, including free indices. It proves that weakening and simultaneous substitution commute with reading constructors. |
| Recover kinded conversion | [Conversion](TLCA12/Conversion.lean) joins raw β-conversions, lifts each reduction from its kinded end and identifies the common reduct by injectivity. |
| Present the input | [Source](TLCA12/Source.lean) represents every context slot and lifts all six typing rules. |
| Lower | [Peng’s collapse theorem](https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/FomegaCollapse.lean#L41-L51) changes the typing and preserves the term and number of term slots. [How the proof handles two uses](../sources/peng26.md). |
| Recover the restricted rules | [Target](TLCA12/Target.lean) converts the numerical order bound into first-order kinding. It uses [conversion reflection](../formal/FrontierResearch/Lowering/ConversionReflection.lean) to meet the stronger intermediate-step requirement. |
| Assemble | [lower](TLCA12.lean) uses a singleton ground context and checks every term slot. `collapse` gives the forward implication. `typable_iff` uses the existing reverse embedding. |
| Compare the presentations | [Saturated](TLCA12/Saturated.lean) covers template instantiation and the binary conclusion. [RankedInput](TLCA12/RankedInput.lean) and [Normalize](TLCA12/Normalize.lean) give the independent, conversion-preserving direction. See [C259](../research/claims/C259.md). |
| Test | [Inhabited controls](TLCA12/Controls.lean) and [consequences](TLCA12/Consequences.lean) are downstream of the main proof. |
