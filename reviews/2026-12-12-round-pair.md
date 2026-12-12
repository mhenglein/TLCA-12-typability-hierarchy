# Checking two parallel rounds and the self-application case

[Proof revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/b89a2d28004e548842f2ae75b47cd2ed193960ba) · [Attempt](../notes/2026-12-12-round-pair.md) · [Lean client](2026-12-12-round-pair.lean) · [C208](../research/claims/C208.md) · [C209](../research/claims/C209.md)

## Statement readback

* `RoundPair.typable` takes just `Develop m n`, `Develop n w` and `redexes w = 0`. Its conclusion is `F1.Typable m` for the initial syntax. The developments allow reflexive steps. At β the **developed** body must use the binder. The result does not require every binder in the program to be used. No choice of Fω context or result type has to be preserved.
* `RoundPairSupport.support` takes a positive occurrence in B and a second development of B[U/x] with a good endpoint. It returns a development for U itself. In the operator case the proof rebuilds the developed lambda even when that lambda is absent from the final term. Removing a surrounding binder by renaming down may merge indices. The proof renames back and compares normal endpoints of the same input using `NormalHead.normalDevelopment_complete`.
* The fresh-domain case in `RoundPairScope.under_fresh` shifts free type variables below the quantifier and preserves the bound type index zero. `fresh_good` uses the no-call assumption only on the newly generalized variable. In `restore` the fresh type is instantiated at the argument type for each call. The identity can return that very type.
* `RoundPair.self_input` classifies a sufficient typing of v under the width bound. Its two alternatives need not be exclusive. In the contracted case the right copy of V must develop to a lambda, excluding any call of the developed parameter. `RoundPairSelf.supply` and `shared` use the exact same closed scheme. The input conversion is an F₁ constructor β-step with a proper domain. The result is allowed to depend on the chosen unary constructor.
* `RoundPairSelf.three` separately constructs a three-round path for nonempty lists. `typable` also covers the empty list. Neither statement concerns arbitrary operators or proves the necessity of a unary kind for every typing.

## Independent checks

The scope proof's author independently checked the classification and list construction at `063d1a8` with the four outstanding premises. The support proof's author checked the main induction, scope cases, revised binder argument and tests at `b89a2d2`. The integrator reviewed the two contributions and read back the final types. The source revisions agree on the list hypotheses, and the final proof discharges all four premises.

The list review raised two scope checks. The integrated client now applies `shared` directly to the mixed list, applies `at_bottom` under a binder and uses `typable` at arbitrary lengths. The individual call type is existential. [C185](../research/claims/C185.md) is a different result about a different operator and prescribed results. Here the input condition is essential. The two-round review also flagged the open status in the earlier question file, updated in this record set.

The executable control `nextTerms` lists the root and both children, including steps under lambdas. `listed` proves by induction that every ordinary step is included. Only this direction is needed to rule out all ordinary paths of length one or two for Δ R. A concrete path of length three checks reachability. A separate argument inverts every possible first parallel development of (λd.h (d I)) Δ and applies C147's complete check to rule out a second round finishing it.

The client also constructs mixed calls below a binder and an exact closed typing of a single list containing I, λz.λh.h z, the receiver itself and I I. It checks empty and arbitrarily long lists, and excludes Δ as an input by the failed one-round check on Δ Δ.

## Reproduce

```sh
python3.12 scripts/check.py
(cd formal && lake build && lake env lean -t 0 ../reviews/2026-12-12-round-pair.lean)
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d)/receipt"
```

The 30 new declarations are in [the audit](../formal/audit.json). The top-level typing results use `propext`, `Classical.choice` and `Quot.sound` in Lean 4.33.1. The three-round path theorem and both length exclusions do not depend on `Classical.choice`.
