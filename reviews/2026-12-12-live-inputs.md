# Review of the closed input and the innermost redex

12 December 2026 · base `33bc08acd2fc6a3c323a5d2aaec9d4170200121b` · proof tree through `bcfaffb990317e27f36264cc81aa5ed50dae6ba1` · clients at `15b5918db912c0d7a324109721d2be8e9c70cf8e`

## What the statements measure

- [C191](../research/claims/C191.md) through [C194](../research/claims/C194.md) and [C197](../research/claims/C197.md) concern **prescribed** requests. The source may use Fω. An output of the form Gⁿ X is open at X, even though the declaration H I → H G under ∀H is closed. The single-binder proof allows any first-order arity. The exact minimum needs a separate zero case and an F₁ construction at one. Neither follows just by rejecting some one-binder proofs.
- [C195](../research/claims/C195.md), [C196](../research/claims/C196.md) and [C199](../research/claims/C199.md) let both the declaration and result change. A paired input constrains only the first argument of the predicate `Pair r a b`. It does not force b. The same list r occurs at two distinct binding depths. Any actual input witness lives in the empty contexts for Q166. The existence of the two-binder typing is a premise of `Last`, not a conclusion about arbitrary raw lambdas.
- [C198](../research/claims/C198.md) and [C200](../research/claims/C200.md) return to the full [statement](../research/problem.md). In the forward implication, collapse applies directly. In the reverse implication a hypothetical failure yields a critical term and then an innermost contraction. Each immediate reduct already has an F₁ typing. The missing step is an F₁ typing of the original. The restriction on calls applies even when the redex body has other redexes, provided the operand is normal.

## Independent checks

Two read-only reviewers inspected the definitions and proofs in stages. Their checks covered support and the bare-input argument, the instantiation at a fresh variable, the exact receiver extraction, the changing declaration, both directions of the one-redex encoding, strong normalization in the last-failure argument and contextual restoration. The first width result excluded singletons only. The follow-up proves the zero exclusion directly. The first reduction statements repeated some assumptions about the chosen reduct. The final versions use the hypothesis on all reducts once. These are machine-assisted reviews.

The checked clients use actual terms in both positive and negative tests.

| Client | Check |
|---|---|
| [Dependence](2026-12-12-live-inputs.lean) | An order-two redex hides an erased copy of X. Reuse the replacement under a larger kind context. Reverse the asymmetric side. Exercise one template at different variable positions. |
| [Powers](2026-12-12-live-inputs-powers.lean) | Use two inhabited requests, an order-two positive, unequal counts 2 and 5, equal counts, zero positions and a change of constructor that makes different counts agree. Check the actual two-use lambda. |
| [Retyping](2026-12-12-live-inputs-retyping.lean) | Accept a redex and reject a term that still fits. Transfer the singleton and the failure at zero for self-application. Check preservation of an open exact result under generalization. |
| [Contractions](2026-12-12-live-inputs-steps.lean) | Test variable duplication, the missing slot after erasure, both remaining syntactic alternatives, a global h applied to a local y and an inner z applied to y. Check a protected call under a binder. |

No client assumes the existence of a critical TLCA term or a last failing singleton. The two difficult alternatives have examples with positive typings. These delimit the tests. They cannot establish a counterexample.

## Replay

From the repository root run the following with the pinned Lean 4.33.1 toolchain and Python 3.12.

```sh
python3.12 scripts/check.py
(cd formal && lake build)
for client in reviews/2026-12-12-live-inputs*.lean
do
  (cd formal && lake env lean -t 0 "../$client") || exit 1
done
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d)/receipt"
```

The axiom ledger covers all 123 new public declarations. The integrated revision and workflow links belong on the [global issue](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/7) and each scoped issue. The source audit in [Q008](../research/questions/Q008.md) is independent of these proofs.
