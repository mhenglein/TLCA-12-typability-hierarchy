# Review of the endpoint type and two-round inputs

The [standalone client](2026-12-12-pair-exact.lean) passed on [86c2839](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/86c2839cfa785fbf565d3dd7622a38284ea9b6a4). It checks the original terms in F₁. The source requires no Fω typing. Both uses of “round” refer to [non-erasing parallel development](../research/claims/C147.md), including under lambdas.

## Revisions and repair

1. [0a85ebd](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/0a85ebd195e9ff85299fa58181ce422005d554d6) proved [C224](../research/claims/C224.md) directly. An independent reviewer checked lifting, substitution and both application cases. Scratch probes included a hidden lambda under another binder, a delayed application and an open variable.
2. The first attempt to supply every old call from the canonical type alone left a gap. The consumer needed ∀A B.A → B. The available ∀A.A → ⊥ did not expose a result quantifier outside the arrow. Treating the codomain as immediately instantiable would skip a typing rule. The failed construction establishes no impossibility for the term.
3. [59d2fe1](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/59d2fe187d17c890ea41384a96dc8a81e2c46b5c) repairs this in [PairFlexible](../formal/FrontierResearch/Lowering/PairFlexible.lean). It generalizes the result before a copy can be made. [PairExact](../formal/FrontierResearch/Lowering/PairExact.lean) now specializes that theorem. The two derivations are in history, with only the stronger induction retained.
4. [PairOffers](../formal/FrontierResearch/Lowering/PairOffers.lean) reorders the two quantifiers by instantiation and generalization. [PairList](../formal/FrontierResearch/Lowering/PairList.lean) obtains the normal image of the original input from its own two rounds. [Reconciliation](../formal/FrontierResearch/Lowering/SelfEarly.lean) checks this image in the schedule from the full program.

A second readback at 59d2fe1 checked the outer quantifier, protected variables, both beta cases and the specialization at ⊥. Independent probes included late, active and unused lambdas, a delayed call with an open head and a term under a binder. All passed. The two-round source theorem is independent of list syntax. The three-round use below is specific to [C225](../research/claims/C225.md).

## Checks that distinguish the statements

| Test | What Lean verifies |
| --- | --- |
| `common`, `duplicated` | Two independent paths to the same normal result type the two original terms at one computable type. One input is copied before normalization. |
| `before_last` and both concrete instances | The normal result can start with two lambdas, including a variable that crosses another quantifier and an active outer parameter. |
| `independent`, `late_clients` | The raw (I I) (λx.h x) can take ∀A B.A → B. It is used in both the ordinary and self programs. The latter types at all self-depths. |
| `actual` | No prescribed order, visible-lambda premise, width or source typing is needed. It applies to this list syntax with a normal used operator and two-round inputs. |
| `diagnostic` | The literal domain of D(Δ) is ⊥, which cannot type I. An alternate declaration types (λd.d I) Δ at D(I). This is a limit of the direct proof strategy. It leaves open [Q203](../research/questions/Q203.md). |

## Replay

From `formal/` with Lean 4.33.1 run

```sh
lake build FrontierResearch.Lowering.PairList
lake env lean -t 0 ../reviews/2026-12-12-pair-exact.lean
```

The axiom readback uses only the expected Lean logical axioms. For an independent kernel replay of the full imported library, run `python3.12 scripts/reproduce.py --formal` from a clean checkout of this revision.

The [general three-round question](../research/questions/Q186.md) allows arbitrary programs. [TLCA #12](../research/problem.md) has no bound on rounds at all.
