# Review of the mixed client

[Lean checks](2026-12-11-probe-mixed.lean) build the marked reduct of (λx.λh.h x (x v)) N. The local h is at index zero below its binder. Both uses of x move to index one. Each copy of N still refers past h to z. The proof records both requests before attempting to restore the original application.

- For v = I the receiver can still demand P. For v = λy.y y, the reduct at that receiver still works, but the original fails in Fω for every final body result. Changing only P to Q gives a positive original. A separate input uses a unary constructor and keeps a live result variable.
- The negative proof uses normalized types. Counting raw arrows before conversion would be invalid. In `Pair r a b`, only the input a is constrained. The placeholder b lets the predicate fit a general arrow rule. The application's actual result is preserved by its separate typing judgment.
- The list [A,old] genuinely conflicts. Restoration changes the called copy while keeping h's domain and the final result. The scan retains a use under a lambda supplied to x, rejects dropping a nonlambda call and permits a direct argument to a free head.
- The three-to-two example checks a change of input type. It makes no claim that this particular argument needs two binders.

Independent readback covered the lookup obstruction, scope of the exact equivalence, dependency order in the transport lemma and the short-list consequence. The latter requires exactly one retained use in the marked proof. It is a necessary condition for criticality.

From `formal`, run `lake build` then `lake env lean -t 0 ../reviews/2026-12-11-probe-mixed.lean`. [Mixed issue](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/162) · [Self-application](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/163) · [Two binders](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/164)
