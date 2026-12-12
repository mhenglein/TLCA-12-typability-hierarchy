# Independent review of the fresh-atom test

**Pass for [C252](../research/claims/C252.md), [C253](../research/claims/C253.md) and [C254](../research/claims/C254.md).** Two reviewers checked the statements against [Dudenhefner 2021, Definition 12 and Lemma 17](https://www.ps.uni-saarland.de/Publications/documents/Dudenhefner_2021_SystemF.pdf#page=3) and built separate Lean clients. The paper proves its lemma in System F. The proposed extension to F₁ changes the kinds that can be quantified.

## What each check covers

* [b466689](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/b4666896fd39cd5611af6463f77e40dd60705c6e) and [1dde55c](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/1dde55c82f80506e96efbf0507471f518123db3c). A reader reconstructed the raw test independently and checked the positive and negative halves. Another contributor proved the impossibility of both payloads by inverting an arbitrary Fω judgment. The inner declaration is x:A → A for a type variable A. Implicit operations cannot make the first call return an arrow. At the top the kind and term contexts really are empty. The unary H is introduced inside the proof.
* [1778d33](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/1778d33ed411910888fe74c5acd1b7c4ed4b608c). A separate review of the positive construction tested occurrence counts, a used and an unused type variable, the rejection of the first scheme, the exact linear term and the ordinary F₁ judgment obtained from `Checked.first`. The check concerns universal binders in term judgments and type arguments. The ordinary F₁ conversion proof between the checked endpoints may contain intermediate expressions outside this check. Constructor abstractions may ignore an input.
* [96590c0](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/96590c0eb6ace8e44d3ad05e56b29631e4d16aa8). A reader reconstructed the type of y with two unary constructors. For the singleton list containing I, they derived the exact closed typing and recovered the input typing by inversion. They checked that only the construction direction needs closed inputs. This theorem uses ordinary F₁. It does not combine the two additional restrictions.

## Reusable checks

The [public client](2026-12-12-fresh-atom.lean) spells out J, counts each variable in M and tests the shorter λz.x z at a fresh atom. The latter succeeds under x:A → A. It tests type-variable scope below a constructor lambda, a two-element list [K,I] in both directions, and a list with an untypable member. Each witness uses the actual hypotheses. The library audit adds 36 public declarations.

```sh
(cd formal && lake build && lake env lean -t 0 ../reviews/2026-12-12-fresh-atom.lean)
tmp=$(mktemp -d)
python3.12 scripts/reproduce.py --formal --output "$tmp/repro"
```

The result excludes a way to force a declaration. It leaves [the atomic retyping question](../research/questions/Q056.md) open because the failed declaration is already impossible in Fω. [Working notes](../notes/2026-12-12-fresh-atom.md) · [Integration checks](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/236)
