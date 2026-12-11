# Review of normalization, critical heads, and joint suppliers

The proof tree for [revision 347c25f](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/347c25fab2433a104bbb53aa8fc9b2b9fd4f05a9) covers the original Curry-style rules and full term β-reduction. The target throughout is an F₁ typing of the unchanged raw term. Its type and context may change when the conclusion is existential. [Problem statement](../research/problem.md)

| Statement | What to check |
|---|---|
| [Fω normalization](../research/claims/C139.md) | `Strong` is accessibility for every ordinary β-step, including a step in a lambda body or an operand. Constructor β-conversion respects the actual model by a kind-preserving join. All six typing rules are interpreted. |
| [Closed inhabitation](../research/claims/C140.md) | The kind context is arbitrary. Both C and D are proper there, the term context is empty, and the forward implication derives a path to identity. The converse supplies identity at the displayed type. |
| [Exact erasure split](../research/claims/C141.md) | The survivor keeps the original F₁ context and result type. Every erased residual gets a separate existential typing. Nested erasures, a divergent payload, and an erasure open under a binder are [executable examples](2026-12-11-split-erasure.lean). |
| [Joint source test](../research/claims/C142.md) | P is a supplied closed first-order type. Both calls reuse the same declarations. The complete example has two different higher-order choices, and the split route accepts an operand trace that actually uses a higher-order instantiation. |
| [Critical head](../research/claims/C143.md) | The argument covers open terms and both directions of the global equivalence. `Below` descends by one β-step or one syntactic child. At a critical term the typings of different children may differ. [Positive duplication and open head erasure](2026-12-11-critical-head.lean) |

## Independent replays

A fresh reader built `CriticalHead` from a separate Git archive of [347c25f](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/347c25fab2433a104bbb53aa8fc9b2b9fd4f05a9). The reader checked an open Fω-typed term, a reduction under a lambda, and a nonnormal closed Leibniz inhabitant with a free type variable in its kind context. Both directions of the two global equivalences compiled. The reader found no missing model law or strong-normalization premise. The committed client also checks strict structural descent as one relation. Lean's axiom queries for the reviewed declarations returned only standard Lean axioms. [Normalization and critical-head client](2026-12-11-normalization-client.lean)

A second reader used clean archives of the [initial two-call proof](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/8d2f2a94546b9229508d5fecaee49059c4874b5c), [split procedure](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/42abb6351afeb9e9c0f9bf8f8fa4975e8936e96c), and [revised source criteria](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/17ec2fb4c871708397d9ff7d069d9d920dee9d71). The reader built a new supplier body in which x is used once at H I and again at H D. The original and revised programs type-check. For an arbitrary P, finding any passing operand trace is equivalent to finding the target typing at P. At U the raw split test accepts any source typing when its outputs are normal. The committed client replays this distinction and constructs the operand trace from source rules. [Independent supplier and exact operand test](2026-12-11-joint-source-client.lean)

The split reader checked a terminating erased operand, a retained divergent operand, and an unchanged open erasure. The standard build at those earlier revisions covered the previous audit list. The new modules were also built explicitly. The release audit adds the new declarations to the inventory. [Residual examples](2026-12-11-split-erasure.lean) · [Audit inventory](../formal/audit.json)

The release places the new constructor-substitution and conversion results in the matching `OmegaConstructorSound` namespace. The audit and review client use those names.

The [fixed-wrapper client](2026-12-11-critical-wrapper.lean) exercises the reverse direction of the exact-type equivalence on an open operator, both at U and after a new type instantiation. It also checks a closed, typable root with exactly two uses and the family-wide exclusion from criticality.

From the repository root, run `python3 scripts/reproduce.py --formal --output /tmp/tlca12-critical-reproduction` with a new output path. To replay a standalone client, build the library in `formal/` and run `lake env lean ../reviews/<filename>.lean` there. The issue threads link the hosted checks for the released revision.
