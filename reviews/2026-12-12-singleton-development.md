# Review of one-step normal results

Base `cc68a77c3b735fbebe72b79e5b7b158489c5cc6d`. [Proof at bc7a325](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/bc7a325ab188f3c92df80d37f57697518d7cc011/formal/FrontierResearch/Lowering/ProbeSingleDevelop.lean) · [Standalone client](2026-12-12-singleton-development.lean)

## Statement checks

- C201 fixes a closed lambda, constructs an actual F₁ typing and fits the singleton [★]. There is no assumption of original typability. The outer variable has P = ∀X.X → ⊥. A neutral result can retain P. Assigning it ⊥ would require an extra argument.
- The parallel theorem uses `NormalHead.Develop`. Positive use is counted in the **developed** body. Surviving copies justify argument normality in the substituted environment. The single-step theorem handles erasure separately with an explicit normal operand.
- C202 concerns existential F₁ typability. `Hit` tracks one actual redex under lambda, operator and argument positions. The full reduct must be normal. In the erased case `common_context` chooses bottom for the slots of the enclosing parameters too. There is no preservation claim for a previously fixed local declaration.
- `critical` needs the operand as a strict subterm. The proof extracts it via `Hit.inside` and `Critical.subterm`. It does not infer that parameters of an arbitrary typed term can always be changed.

## Falsification and replay

The examples include an actual duplicated call rejected by the earlier test, a two-redex parallel development, a normal erased argument rejected by the parallel test, and a contraction in function position. For the same normal open reduct, the client exhibits both an F₁-typable original with an erased open nonnormal operand and an untypable original with an erased divergent operand. This rules out removing the operand condition in general.

The six public theorems use only `propext` and `Quot.sound` in Lean 4.33.1. Check the actual revision with the following commands.

```sh
python3.12 scripts/check.py
(cd formal && lake build && lake env lean -t 0 ../reviews/2026-12-12-singleton-development.lean)
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d)/receipt"
```

The result for one step does not give inversion through a sequence. [Remaining question](../research/questions/Q178.md)
