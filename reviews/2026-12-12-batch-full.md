# Review of the shared declaration for unfinished inputs

[Proof revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/dff71903cde8795fd26c4805515a5865cda211d4) · [C211](../research/claims/C211.md) · [Standalone checks](2026-12-12-batch-full.lean) · [Question](../research/questions/Q188.md)

## What to check in Lean

1. [`BatchFull.Ready`](../formal/FrontierResearch/Lowering/BatchFull.lean) requires a development m ⇒ V and a development b[V/x] ⇒ w with w normal. It puts no normality test on m or V. [`Develop`](../research/claims/C147.md) checks use of a contracted binder in the developed body.
2. [`BatchAdvance.recover`](../formal/FrontierResearch/Lowering/BatchAdvance.lean) uses the occurrence of x to get V ⇒ W with W normal. It proves b[W/x] ⇒ w with exactly the original w. The argument also works under binders.
3. [`BatchVisible.visible`](../formal/FrontierResearch/Lowering/BatchVisible.lean) needs normal b, a call of x, both normal endpoints and a lambda W. If V is no lambda, structural replay forces w = b[W/x]. This contradicts the call test. Merely using x does not suffice.
4. [`RoundPair.at_input` and `identity_input`](../formal/FrontierResearch/Lowering/RoundPair.lean) type m itself. The second proof handles a first round that projects its argument, as well as one that exposes a lambda in the developed body. The [five fields of `Offers`](../formal/FrontierResearch/Lowering/Batch.lean) use W only to specify the types required of m. The old normal case uses `offers_normal`.
5. [`BatchFull.uniform`](../formal/FrontierResearch/Lowering/BatchFull.lean) chooses p outside both universal quantifiers. If the parameter is never called we can use any input type. Otherwise `Batch.select` chooses p for the normal operator. Only the proofs that the original inputs meet the selected conditions depend on the inputs.
6. [`Serves`](../formal/FrontierResearch/Lowering/BatchSpec.lean) shifts the original argument under d. [`body`](../formal/FrontierResearch/Lowering/RoundPairSelf.lean) stores the arguments in reverse order and moves the free receiver from index zero to one. All finite lists are quantified, so every argument order occurs. `shared` exhibits p on both sides of the application. `at_bottom` and `typable` assemble that original term. `three` needs a nonempty list. None of the theorems gives a minimum number of rounds.

## Inhabited tests and limits

* `exact_type` types I (λy.I (z y)) at ∀A.A → A. The first round leaves a redex inside the lambda. This input fails the old normality premise. With b = z (x x) ((x z) z), `path` uses that input and I together. Here the receiver is also z. Binding z makes the original program closed, and `closed` gives it type ⊥ → ⊥.
* `same` gets one p for λx.λt.x (x t) and two lists in contexts of sizes one and five. The examples cover delayed self-application, a delayed function returning a lambda and an open variable.
* `returned` permits (I I) I ⇒ I I ⇒ I when b is x. For b = x z the same intermediate I I cannot finish the call in one round. The negative checks reject specific one-round paths only. They give no untypability result. The empty list type-checks separately.

Two independent readers checked the order of quantifiers, the use of the original inputs and the example clients. The first treated visibility as a dependency. The second checked the combined proof including visibility at the linked revision. Both confirmed the distinction between the typing and the path. The status record has been updated. The general three-round problem [Q186](../research/questions/Q186.md) remains open because a surrounding program can constrain the results.

## Reproduce

```sh
python3.12 scripts/check.py
(cd formal && lake build && lake env lean -t 0 ../reviews/2026-12-12-batch-full.lean)
(cd formal && lake env lean -t 0 ../reviews/2026-12-12-batch.lean)
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d)/receipt"
```

Lean 4.33.1 reports `propext`, `Classical.choice` and `Quot.sound` for the four main typing theorems. The path theorem uses `propext` and `Quot.sound`. All 34 public declarations in the six touched modules agree with the [audit](../formal/audit.json), including 22 additions.
