# Review of parallel reduction and bottom typing

The result concerns a term with an existing F₁ derivation. The reduction relation itself has no typing premise. Its four rules match the parallel reduction in the Confluence chapter of *Programming Language Foundations in Agda*. A source redex can develop both children and then substitute. An application whose operator becomes a lambda during the round must wait to contract that application. [Reference rules](https://plfa.github.io/Confluence/) · [TLCA #12 statement](../research/problem.md)

The positive client gives the unreduced duplicating program a concrete F₁ type before invoking the theorem. Its argument computes free index 1. An ordinary step in either child, or at the root, leaves the head hidden. The negative client exhibits an F₁-typable term which does reach a free head but misses in one parallel round. A third client gives the selected variable a type from which it can obtain ∀X.X by instantiation. The other free declaration is rigid. [Constructor-level tests](2026-12-11-parallel-head.lean)

Replay each Lean client from `formal` with `lake env lean ../reviews/<filename>` after `lake build`. The issue records the integrated commit, clean kernel replay and review results. [Issue 145](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/145)

## What the two calls can force

[Q139](../research/questions/Q139.md) asks for ∀X.X on the unreduced subject with its free names in a uniform context. [TLCA #12](../research/problem.md) allows any result type and a new context. The difference is essential. The two terms below already have F₁ typings. The negative results quantify over well-formed Fω contexts.

| Check | Evidence |
|---|---|
| A new identity redex after substitution, with two bare uses retained. The given typing ends at ∀X.X→X. The restored typing ends at ∀X.X. | [Identity client](2026-12-11-developed-identity.lean) |
| A closed function computing the identity passes the bottom test but cannot pass the fresh-type test. It occurs as both operator and value. | [Call tests](2026-12-11-bottom-calls.lean) |
| M has an independent typing with a different declaration of z. Each raw step checks separately. The intermediate under the erasing lambda is the shifted open term z (G I). A separate application uses two copies of M at different types. | [M and restoration](2026-12-11-bottom-counterexample.lean) |
| N reaches z D in two parallel rounds. Its domain property rules out even the usual identity type. An order-two constructor exercises the substitution lemma. A single shared variable shows why the disjointness condition matters. | [N and its domain](2026-12-11-domain-probe.lean) |
| One actual receiver forces P and Q at all result types. The reduct takes those types. Changing its second domain to P restores the original program in F₁. One closed receiver inhabits both types. | [Fixed and flexible receiver](2026-12-11-free-head-conflict.lean) |

Independent scratch builds reconstructed the two raw terms and the positive derivations. The review checked the domain argument in an order-two context, replayed M after the generalization to `transfer`, and checked P and Q independently on the same N. In the negative proof the invariant is the outer constructor of the **domain** after stripping the result prefix. Both requested result types themselves start with a universal.

The first candidate M fails as an example of incompatible requests. [C174](../research/claims/C174.md) types it at the universal arrow and supplies every closed request. N succeeds for that test. Its P and Q conflict already in Fω, which excludes that pair from [Q152](../research/questions/Q152.md).

The earlier one-step, tracing, typed-context and fixed-domain proofs keep their original hypotheses. Their new links point to cases outside those hypotheses. The reference to an unknown witness in [C167](../research/claims/C167.md) was superseded by `BottomCounterexample.failure`. The [issue for the conflict](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/151) records the integrated revision and check results.
