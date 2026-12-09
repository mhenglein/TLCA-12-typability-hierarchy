# Independent review of local Fω lowering

The source question asks whether every Fω-typable raw term has some F₁ typing. The term judgments here use the repository's curried, kind-checked presentation. The separate comparison to Girard's saturated syntax is still open. [TLCA statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Presentation question](../research/questions/Q009.md)

## Source proofs and substitution

An independent reader built the modules in separate checkouts of [the local lowering proof](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/5a9d915) and [the combined carried-scheme revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/bbe79b7). They checked all six raw rules. Ordinary variables use the same projected declaration throughout. A high instance can use the uniform rule only when its body is convertible to an arrow pattern repeating one H G. G may be open. The existence of an unrestricted source derivation by itself supplies no evidence that this condition holds. [Whole-proof hypotheses](../formal/FrontierResearch/Lowering/LocalClasses.lean)

The reader compiled a new instance at kind ★→★→★. The argument was a curried lambda with a genuine ∀H in its body, and substitution exposed two redexes. They also compiled a proper-type substitution under a genuine high quantifier. The former gives β-conversion and the latter gives literal equality. The result kind and ambient kind context in the first-order theorem are unrestricted. [Substitution at ★](../formal/FrontierResearch/Lowering/LocalSubstitution.lean) · [Every first-order kind](../formal/FrontierResearch/Lowering/LocalOrdinary.lean)

## What the examples exclude

- **One variable per binder.** The kestrel instance would require the normal form of one F₁ witness to be both U and U→U. The impossibility includes witnesses with redexes. Two proper target variables type the same kestrel. [Universal negative and repair](../formal/FrontierResearch/Lowering/LocalConflict.lean)
- **Multi-column premises.** The finite producer theorem uses a variable/lambda/application skeleton. The theorem for a computed scheme takes both typings at its input scheme. Its conclusion gives the projected type of the actual instance. In the example with Q and Q→Q, the first row has no convertible F₁ representative and the target rows are U and U→U. [Positive theorem](../formal/FrontierResearch/Lowering/LocalColumns.lean) · [Heterogeneous rows](../formal/FrontierResearch/Lowering/LocalColumnsExample.lean)
- **Scope of the source rewrite.** A finite chain of conversions can hide a quantifier introduction. Substitution into its premise leaves the exact subject, source context and source type intact. The closed lookup example supplies a derivation outside this class, with an explicit F₁ typing of its term. [Source rewrite](../formal/FrontierResearch/Lowering/LocalCuts.lean) · [Closed boundary](../formal/FrontierResearch/Lowering/LocalResidual.lean)

## Executable checks

The integrator replayed the following controls with Lean 4.33.1. Under a target context containing one proper variable, `LocalMatch.pick` recovers that open variable from under a nested ∀. Replacing the outer variable by the nested binder is rejected. The completeness theorem rules out every literal witness for the capture case.

```lean
import FrontierResearch.Lowering.LocalMatch
open FrontierResearch.Problem5.Omega FrontierResearch.Lowering.LocalMatch

private def b : Ty := .all .star (.arr (.var 1) (.var 0))
example : pick [.star] .star b (.all .star (.arr (.var 1) (.var 0))) =
    some (.var 0) := by decide
example : pick [.star] .star b (.all .star (.arr (.var 0) (.var 0))) =
    none := by decide
```

The compiled checker returned true for the original growing-input trace, a chain starting at G₃ of length four, and the computed carried scheme. It returned false for direct matching on the two-input kestrel and the copy hidden behind conversions. For that copy, the independently proved cut-removal rule succeeds. [Growth](../formal/FrontierResearch/Lowering/LocalGrowth.lean) · [Casts](../formal/FrontierResearch/Lowering/LocalCutsExample.lean)

A fresh checkout of [4131853](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/4131853) passed `python3.12 scripts/reproduce.py --formal`. The receipt reports 36 Python tests, 220 exact axiom inventories and a fresh Lean kernel replay. The 57 additions use only Lean's standard `propext`, `Quot.sound` and `Classical.choice`, or no axioms. The experiment manifest contains zero jobs. [Reproduction instructions](../docs/reproduction.md)

## Second independent readback

A second reader rebuilt the combined tree at 4131853 and ran the 220-declaration fresh-kernel audit. They compiled an open curried-binary substitution with a genuine β-redex, a conversion check on both the body and argument, and open-lookup proofs through cut removal and constructor conversion. They checked the six-rule embedding and both implications of `typable_iff_ordinary_proof`. They also read back the exact carried target, where the instance λh.g X uses the outer g and X, and checked both outer generalizations in `closed_carried`. The central first-order substitution, cut-removal and ordinary-proof equivalence theorems each use only `propext` and `Quot.sound`. [Exact global reformulation](../formal/FrontierResearch/Lowering/LocalReduction.lean) · [Computed-scheme proof](../formal/FrontierResearch/Lowering/CarriedSchemes.lean)

## Shared declarations

The first reader separately built [b67a824](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/b67a824). They checked that both positions in λp.p p read the same two-column scheme and use different constructors. Their own closed example λq.λp.p q used two different marked declarations at different indices. One body was a single leaf and the other was an arrow between two occurrences of the leaf. Both source and target typings compiled. The supplied finite schemes are closed, each marked lookup is immediately instantiated, and unmarked instantiations still require the local test. Open contexts, conversions and ordinary generalization remain available around these uses. [Shared lowering](../formal/FrontierResearch/Lowering/LocalShared.lean) · [Same-entry test](../formal/FrontierResearch/Lowering/LocalSharedExample.lean)
