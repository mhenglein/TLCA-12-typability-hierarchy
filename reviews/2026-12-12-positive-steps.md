# Review of the two non-erasing steps theorem

[Proof route](../notes/2026-12-12-positive-steps.md) · [Standalone client](2026-12-12-positive-steps.lean) · [Proof revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/83c7a440deca2a78b8af0208e5a1e05839737bb6)

## Readback

- `Hit b u m n` records a particular β-step (λx.b) u anywhere inside m. The two use conditions in `CriticalPositive.typable` concern these exact bodies, including the body as it stands *after* the first step. The test `redexes w = 0` counts under lambdas. The conclusion `F1.Typable m` quantifies over contexts and result types for the same m.
- `CriticalPositiveHead.separate` permits an empty list of trailing arguments. It gives an inclusive disjunction. It does not claim that a term with a head step first is untypable. `CriticalSpine.reflect` is used from the rearranged typing to the original. `CriticalSpine.contract` identifies the two reducts exactly.
- `CriticalPositiveBody.existing` chooses a redex in the old body, lifts its contraction under any number of binders, and uses uniqueness to match the recorded second step. The occurrence equation for a lifted substitution preserves the selected binder count. A positive step preserves the outer use needed by `Develop.beta`.
- `CriticalPositiveCall.uniform` gives one type of the operand, fixed for all bodies and endpoints within scope. Each body typing may pick its own result. The neutral-result condition applies to the developed image. The ordinary domain is unrestricted only in the polymorphic branch of the identity test. `Round.beta` checks the developed argument if the developed body ignores it.
- In `CriticalPositiveLimits`, a path to a term admitting a self-step contradicts Fω strong normalization after subject reduction. F₁ inclusion then gives the other exclusion. A failure of raw typability cannot witness the separation asked for in [Q007](../research/questions/Q007.md).

## Independent reading

Two workers reviewed code they did not write. The body-case author read the shared declaration, erasure witnesses and client at `03a3d26`. The head-case author read the old-redex argument and the combined proof at `83c7a44`, including the additional controls in `3e9d911`. The integrator read both worker proofs and checked the combined examples. These are static reviews plus a separate Lean replay.

The first review distinguished a guarded round from arbitrary normalization. It also asked for an explicit ordinary path for the erasure example, tests of both identity outcomes on Δ, and a visibly fixed type for the two mixed calls. [Follow-up](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/ff2b513b3d7eda480dbdfde39318b4f26b0f3811) adds these checks. The path composes the initial β-step with `ParallelHead.Round.steps`. The example fails the Fω premise. The second review found no missing position or index error. The erasing case of [Q178](../research/questions/Q178.md) stays open.

## Inhabited tests and limits

The client calls the unrestricted raw theorem on Δ I, a contraction already inside a body in both orders, a trailing free argument, and two separate arguments below a lambda. It also tests a linear head with a reducible operand. Two positive self-steps of Δ Δ demonstrate the need for a normal endpoint.

For the computed type the client checks actual expressions by definitional equality. It uses a family of arbitrary finite nesting depth, a single declaration for mixed lambda and neutral arguments below a binder, a shifted free variable, and a function calling its own parameter. It tests both discarding a normal argument and discarding a reducible argument after its development. No example assumes the existence of a critical term.

## Replay

```sh
python3.12 scripts/check.py
(cd formal && lake build && lake env lean -t 0 ../reviews/2026-12-12-positive-steps.lean)
python3.12 scripts/reproduce.py --formal --output "$(mktemp -d)/receipt"
```

The 21 new public declarations are listed in [the audit](../formal/audit.json). Lean 4.33.1 reports only `propext`, `Quot.sound` and `Classical.choice` across them. The computed declaration, its uniformity proof and the examples refuting unrestricted erasure do not depend on `Classical.choice`. The general two-step proof does.
