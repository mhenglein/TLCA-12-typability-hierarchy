# Which type equalities can cut feedback?

13 December 2026 · tlca12-networks · [#249](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/249) · base `dde716164a0df29c0e3ddb481131529b54d41a3d`. Proof outline before implementation. Related to [A004](../research/approaches/A004.md) and [C255](../research/claims/C255.md).

## Conjecture

Take any solution of a finite system as in A004. Call a vertex rigid when every observation of its assigned type has the same tree under a fixed interpretation of free constructor variables. A simple type has this property in Peng's base environment. If each cycle contains a rigid vertex, we expect one common solution in the binary projection calculus. Rigid vertices should retain their observation trees. In particular a simple arrow tree should survive up to identification of ground names and an equally long block of unused binary quantifiers at every node. The original terms may contain arbitrary redexes.

## Route

Use Xuyang Peng's pinned `Omega.interpret`, `Wins.sound`, `Form.Real.good_join`, `Good.mono` and uniform truncation. Cut outgoing edges of rigid vertices for sorting only. Assign a positive point to each vertex in forward order. At fixed points, the possible trees are directed under same-term specialization by joining two negative tests. Every chosen output tree requires a finite list of allowed input trees, by soundness. Work backwards, refining the requested trees of earlier producers to satisfy all later occurrences at once. At a rigid input there is only one possible tree, even before its definition is treated. Finish all judgments with one common truncation bound.

## Falsification and limits

Try a self-loop, a two-cycle and duplicate inputs. Treat quantifier insertion under an arrow as a real change. Removing an unused quantifier at the root does not prove its removal below an arrow. An attempted counterexample using (λz.λx.x) (D D K) fails. D D K is excluded only at order zero. Peng's positive typing gives precisely the required F₁ derivation with result a → a. An inability to remove a binder in this proof need not imply impossibility for a different proof.

## Validation

Check the exact judgment against the intrinsic source, variable scope, the order of the two choices, the single shared declaration and the uniform bound. Require a clean Lean build, axiom audit, replay by two kernels and an independent adversarial review. Keep a literal simple-interface theorem open unless proved separately.

## Second question and outline, before proof

Can marked declarations keep a prescribed arrow tree *on both sides* of descent? Permit arbitrary unused quantifiers at any node and opaque neutral heads at leaves. The class should be closed under the output translation. Extend the observation lemma through vacuous quantifiers using naturality, prove that evaluation merely adds vacuous blocks to these trees, then apply the two passes. This also tests whether an endotype can hide behind vacuous binders.

For a fixed partial prescription, remove the marked vertices for cycle detection only. If a cycle remains, choose Peng's witness on that cycle. Omit the marked definitions, fill their declarations by their prescribed trees over a fresh variable, and show that recovering an endomorphism only needs the definitions on the routed cycle. This should prove necessity even with normal bodies wherever there is a definition. For total systems choose the identity shape on all marks instead. A prescription that demands an uninhabited closed result at a defined vertex could make a total test vacuous.
