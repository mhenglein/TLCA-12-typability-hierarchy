# Three arguments and two uses

**Independent review passed for the five stated results.** [TLCA #12](https://tlca.di.unito.it/opltlca/opltlcasu19.html) stays open. These results separate two counts. In λr.r (r K K) K the same variable occurs twice, and each occurrence takes two arguments. In λr.r K K there is only one occurrence.

## What the readers checked

* [2d73c7e](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/2d73c7e5fc44235494923a00bde5fb832433fe3b) · [C247](../research/claims/C247.md), [C248](../research/claims/C248.md), [C249](../research/claims/C249.md). Readers compared the source and target rules, the count under binders, and the two quantifiers in the four-argument reduction. Separate Lean examples covered zero to four arguments, nesting, shadowing, a discarded term, and a context mixing protected and replaced declarations. An independent inversion proof used `NormalSpine.Covered`. The committed proof uses `LookupNormalForm`.
* [e71d310](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/e71d310309ed01298152b38f372a4c1ef5b1c265) · [C250](../research/claims/C250.md). A reader checked both directions of the exact judgment for q K and p K. They instantiated the proof at an open variable and a compound p, and checked the closed canonical identity example. The weaker condition that an occurrence takes just one argument is essential for the call below λx.
* [cf30cef](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/cf30cef08872699c452ef0ad384f8c49dd471597) · [C251](../research/claims/C251.md). A reader compared `One`, `OneAtThree` and `Q056ExactAt` to the questions. They checked the zero- and one-lambda exclusions, the two-lambda splice and the reverse construction with s = λz.z x. Lean verified the exact source judgment for s I, normality, scope, use of every binder and the count. In `Splice.G = [Y, X]`, the variable at index 0 is y and the one at index 1 is x. The result must be X.

## Checks retained in the repository

The [standalone Lean file](2026-12-12-threeuses.lean) builds source derivations and checks conclusions without adding assumptions to the library.

* It uses an input with a higher-order quantified type in the discarded position while the ambient kind context stays first-order. It checks an exact W result and an atomic arrow result.
* It constructs both premise typings of λr s t.t K K (λg.g r s) and tests both forms of duplication. A separate four-argument call has an explicit F₁ typing. Passing the bound says nothing about failure beyond it.
* It checks two occurrences sharing a declaration, the open p case, the canonical test and the two applied uses. It rules out the proposed exact Fω source for λr.r I I. A second one-use example takes s = λz.(z z) x, which uses its own parameter twice.

## Limits

1. [C247](../research/claims/C247.md) constructs `F1.HasType` relative to the chosen context. To conclude `F1.Typable` supply a first-order kind context and well-kinded F₁ declarations.
2. An F₁ typing of an application need not exhibit its Fω operator type. The general exact converse in [Q232](../research/questions/Q232.md) remains open. The canonical family has its own equivalence.
3. [Q052](../research/questions/Q052.md) and [Q056](../research/questions/Q056.md) are equivalent. Neither universal assertion has been proved here.

## Reproduction

Run from a clean checkout using the [pinned Lean toolchain](../formal/lean-toolchain). The library audit includes all 54 new public declarations. The standalone examples are separate from the audit.

```sh
(cd formal && lake build && lake env lean -t 0 ../reviews/2026-12-12-threeuses.lean)
tmp=$(mktemp -d)
python3.12 scripts/reproduce.py --formal --output "$tmp/repro"
```

[Investigation notes](../notes/2026-12-12-threeuses.md) · [Integration checks and revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/230)
