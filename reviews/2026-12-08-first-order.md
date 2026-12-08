# Review of the first-order calculus and numeral-family proof

Reviewed on 8 December 2026 for A001, C001, C002, Q001 and Q002. The integration reviewer reconstructed the two inductions from the original problem and Girard’s rules, then compared them with the formal worker’s declarations. The #5 syntax and numeral proof are shared inputs. A second reviewer independently reconstructed the family, compiled its pinned upstream Lean source and checked the freshness and zero cases. [Repaired core at 84f3b4b](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/84f3b4bb4e93f15b49191b7e487f6b119a4e8bb0) · [Integrated order and substitution tests at bd8dc8b](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/bd8dc8beeee7eeb6146b18b32980b315ba84159e)

## Which result was ported?

The upstream file contains two different judgments for the same numeral family. Here the target is the Fω derivation culminating in `numeralPairKTyping`. Its separate `positivePairKTyping` theorem assigns a recursive type in the positive-recursive calculus. That μ-type is outside the syntax of F₁. [Pinned upstream file](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/512e7fe7ff105e71fcb361ee328d7f988ece6deb/formal/Problem5/Work/Q010.lean)

I compared the pinned source with the local copy. Removing only the namespace prefix `FrontierResearch.` makes both raw syntax and unrestricted Fω rules byte-identical. The nine definitions `iterTerm`, `numeral`, `iterTy`, `liftAt`, `stage`, `powerAt`, `domain`, `prepend`, and `arrows` have identical declarations. Separate de Bruijn indices for term and type variables prevent a type substitution from modifying the subject.

## A failed conversion test and its repair

The first branch revision [18d4a9b](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/18d4a9b) restricted the binder in a β-step but left its argument unchecked. In a context with one proper type `a`, let `H = λf:(★→★).f` and `U = (λx:★.a) H`. I checked in Lean that this revision derives both `Conv U a` and `¬HasKind [★] U ★`. Symmetry and transitivity then admit `a → U → a` as a conversion chain. This demonstrates a flaw in the rule even though the intended numeral family does not need that chain. The original curried-binary test also resolved the earlier Fω kinding name because it preceded the restricted definition.

The revised conversion carries a kind context and the common kind. Reflexivity requires a kinding derivation. Every β-step checks the body, argument and reduct. The endpoints of each congruence have compatible kinds, and transitivity joins two proofs at exactly the same context and kind. The explicit β-reduct premise follows from first-order substitution. The revised binary test lives after the restricted kinding judgment.

## Direct check of the numeral argument

The inner numeral iterates a map yielding `f a`. At iteration `j` it instantiates that map at the proper type `fʲ a`. The outer numeral instead uses a single closed declaration for its repeated function. At stage `j`, it instantiates the declaration's unary connective at `λa. f^(n^j) a`. The body applies a unary connective to proper types throughout. Iterating it `n` times gives `n · n^j = n^(j+1)`. Generalizing a type variable requires the variable to be fresh in the types of free term variables. The inner map already binds its argument type, and the outer repeated function has a closed declaration. Those are the two potentially nontrivial freshness checks.

The final instantiation substitutes `λa. P → a` with closed `P = ∀X. X → X`. K returns its first argument, so K has the one-step type this map expects. The output has `n^m` additional arguments of type P. For `m=0` there is one even if `n=0`. For `m>0,n=0` there are none. For `m=n=2` there are four. These counts describe the type assigned by this proof. Other valid types for the same subjects are allowed. [Ordinary proof](../research/claims/C001.md) · [Girard, appendix A.1](https://doi.org/10.1016/0304-3975%2886%2990044-7)

## Scope

The unary connectives in this proof are fully applied in every proper type. They have a direct reading using Girard’s p-ary rules and substitution with contraction. A general equivalence between the curried and saturated systems would be a separate result. The positive control settles this family and the inclusion into Fω runs from the restricted system to the unrestricted system. The reverse implication for arbitrary terms is [the original open question](https://tlca.di.unito.it/opltlca/opltlcasu19.html). [General comparison](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/9)

## Verification

- **PASS.** In Lean 4.33.1, `firstKind_iff_order_le_one` proves the exact numeric bound for **all** constructor kinds. `kind_instantiate` and `typing_is_proper` check that substitution and implicit term typing preserve kinding. The proof accepts a curried binary expression in the restricted judgment and rejects the bad β-expansion above. [Boundary lemmas](../formal/FrontierResearch/Problem5/F1/Boundary.lean) · [Negative and positive controls](../formal/FrontierResearch/Problem5/F1.lean)
- **PASS.** The closed family has an existential typability witness with no assumptions. Two separate examples check the full zero-base and zero-exponent cases at their expected types. The inclusion `typable_embed` works for any pure term. [Family](../formal/FrontierResearch/Problem5/F1/Q010.lean) · [Embedding](../formal/FrontierResearch/Problem5/F1/Embedding.lean)
- **PASS.** `python3 scripts/check_formal.py` checked the exact dependencies of 21 declarations, then replayed their compiled import closure with `leanchecker --fresh AxiomAudit`. The only logical axiom in the family theorem is Lean’s standard propositional extensionality, `propext`. The audit rejects `sorryAx`. [Inventory](../formal/audit.json) · [Verification instructions](../docs/reproduction.md)

**Review outcome.** The evidence establishes C001 (the full numeral-family typing) and C002 (the first-order-to-Fω inclusion) in the stated rules. Q009 remains open for the system-wide comparison with Girard. The issue handoffs record the final revision and its verification results. [Rules handoff](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/1) · [Family handoff](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/2)
