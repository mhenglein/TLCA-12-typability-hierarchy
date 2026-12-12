# Independent checks of the last identity test

Two independent readers checked the Lean reductions and their hypotheses. Both reported a pass for the stated claims. The [original question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) remains open. [C246](../research/claims/C246.md) proves an equivalence and gives all the prefix typings. The last application still needs a compatible F₁ typing in general.

## What was tested

| Revision | Evidence from the [standalone client](2026-12-12-components.lean) |
|---|---|
| [18b8adb](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/18b8adb6f5c763812fff8ed676dd6a47d73c76b3) | [C243](../research/claims/C243.md) was tested in context [D,B] with b and c different variables. A second case uses b = λr s t.K and c = I. Lean verified both projections, a target application at W and the recovered self-application. |
| [b8604ba](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/b8604baa9eb41306ae319cd8f87fd807ee7dba47) | [C244](../research/claims/C244.md) was tested on λr s.s r r. One declaration handles both self-call forms and a variable in a nonempty context. The combined client also exercises an order-two constructor applied inside the result. [C245](../research/claims/C245.md) was checked on the early and late projections with closed and open operands. |
| [672e30f](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/672e30fdd923e09afdc69d31044a0b50ee358e54) | [C246](../research/claims/C246.md) was checked with different free variables for f and u. Both wrapped forms preserve the exact result. With p = I, the client constructs the full test, the prefix at ⊥ → ⊥, the negative judgment for I at ⊥, and two successful whole programs at W. |

## Points checked on readback

* There are **two** single-use contractions from L L to b b c c. The first reading counted three. Rechecking the two `LinearSteps.cons` calls in [`LiveComponents.path`](../formal/FrontierResearch/Lowering/LiveComponents.lean) resolved the count. Selecting a component with a projection takes three ordinary steps.
* The fresh-input theorem requires a closed normal term and an Fω judgment at ∀X.X → T. Only the input shape is retained. [`early_iff`](../formal/FrontierResearch/Lowering/LivePrefix.lean) preserves a judgment at a lambda with a fresh unused binder. Dropping that binder gives an equivalence of typability.
* The term H from [`LiveLast.first`](../formal/FrontierResearch/Lowering/LiveLast.lean) represents any open application. Its fixed-prefix proof needs separate typings in the same context. In the full reduction the closed normal inputs supply them. The two universal tests are equivalent to collapse separately. The proof only asserts the direct pointwise result for the constructed family.
* The reductions back to open terms use [C053](../research/claims/C053.md). There is no assumption from the 1993 paper or bound on the order of intermediate Fω constructors.

## Recheck

From the repository root with Lean 4.33.1, run

```sh
(cd formal && lake build && lake env lean -t 0 ../reviews/2026-12-12-components.lean)
replay_dir=$(mktemp -d)
python3.12 scripts/reproduce.py --formal --output "$replay_dir/repro"
```

The [manifest](../formal/audit.json) includes 51 new declarations. Their axiom sets use only `propext`, `Quot.sound` and `Classical.choice`. The new equivalences do not assume a positive or negative answer to [Q230](../research/questions/Q230.md). See [#229](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/229) for the revision and check results.
