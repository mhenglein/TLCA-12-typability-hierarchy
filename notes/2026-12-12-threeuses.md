# Keeping the two inputs of the last identity test

12 December 2026 · tlca12-threeuses · A003 · Q230 and Q231 · base `6e4789f579b16d0876fd4b7ddb31216e9455fd87`

## Exact question

Can every occurrence of a variable declared at D = W → W keep that declaration in F₁ if it takes at most three arguments? Here W = ∀A B.A → B → A and K = λx y.x. Allow a normal raw term in an open context. Protect any other atomic declarations and give all remaining free variables ⊥ = ∀Z.Z. Seek any result, and the same result when it is W or a chain of atomic inputs ending in an atom. Q230 needs this for two designated variables in one body. Q231 allows any number of such declarations and occurrences.

## Proof outline

1. Read a normal term as a lambda or a head and a list of arguments. Count pending arguments on the function side of each application. Reset at every argument and increase the distinguished de Bruijn index under a lambda.
2. A designated head h has a rigid outer arrow even through implicit type rules. Recover u at W from h u. Replace that first application by K in the source derivation and retain all later type operations. This gives a source typing of K, λ_.e or e after zero, one or two extra arguments.
3. Rebuild each argument separately by structural induction. A head given ⊥ can accept them all. A protected atomic variable cannot take an argument. For h apply the induction hypothesis at W to u. Instantiate h u with an actual type of e and some type of the discarded argument. The short source reductions in step 2 should force the selected result when needed. Open W with two fresh atoms to recover its exact typing without assuming preservation of arbitrary types.
4. Invert the three outer lambdas of C246 at B = ∀X.X → D → D → W. Recover the body at W under t:D, s:D, r:X and reabstract. Use B for both copies and for the shared declaration. Test the boundary with C246's four-argument construction.

## Falsification and limits

Test bare, partial and saturated applications, nested distinguished heads, a discarded argument, a lambda that shadows the head, and the next arity. At four arguments the selected term may have to take a new input. Merely failing the bound proves no untypability. Avoid assuming that the two occurrences of a repeated argument can be assigned different declarations in the same context. Check both target judgments and the hypotheses independently in Lean, then replay the committed tree and its audit.

## Related question Q232

Try the same reconstruction for a head declared directly at W, counting up to two arguments. The projection phase now starts without a preliminary call. For the other direction inspect [C053](../research/claims/C053.md). Each guarded application introduces a call taking three arguments and each guarded lambda introduces a call taking two. Prove the exact maximum for the closed canonical operator. This would give full equivalence for exact retyping on the canonical family and existential typability after applying a general operator to K. The converse for exact retyping on **every** normal operator would require a separate argument.

## Tightening the number of uses, Q233 and Q234

From proof revision `2d73c7e5fc44235494923a00bde5fb832433fe3b`, try q = λr.r p I (λx.r x) with p closed normal at W → W using all its binders. Both occurrences of r are applied. Instantiate the first at the type of p and the identity scheme. Instantiate the second under fresh A,B to reconstruct W. Reduce q K to p K. Test whether the canonical p gives the converse for exact retyping.

For just one r, use [C054](../research/claims/C054.md). If r takes at most two arguments apply the new Q232 result. With a longer call and fewer than two result lambdas, remove r by applying the operator to K. The selected computation must still accept a fresh y:B and return x:A. Its arguments have no r and use all internal binders. Check the contradiction using normalization and [C058](../research/claims/C058.md). For two result lambdas use the splice equivalences from [C056](../research/claims/C056.md). For the converse insert y in the discarded position. Establish that x occurs with the same normalization argument. The target is an equivalence with #56. This would leave the compound, non-erasing case open.

## Outcome

[The general reconstruction](../research/claims/C247.md) works for W through two arguments and for D through three. The proof of the first input uses lookup normalization. A separate argument using `NormalSpine.Covered` reached the same inversion. The bound counts individual calls, even inside arguments that are discarded. The mixed example uses a declaration quantifying over a higher kind. Only the source needs that declaration.

[The last identity test](../research/claims/C248.md) keeps its exact type through three arguments. At four the selected e may have to accept a fresh operand. Setting e = p and that operand to K already recovers the whole problem. [For a projection variable](../research/claims/C249.md) this happens one argument sooner. Some typing of p K suffices for the reduction. Asking p to retain D is stronger and [the converse](../research/questions/Q232.md) is open outside the canonical family.

[The two-use construction](../research/claims/C250.md) succeeds even for the exact judgment of the application, with p allowed to be open. [The one-use reduction](../research/claims/C251.md) identifies Q052 with Q056. Normalization rules out the two missing cases with fewer result lambdas and at least two arguments. In the reverse construction the exact source type of s I forces x to occur, so the example really does use every binder.

The [review](../reviews/2026-12-12-threeuses.md) records revision-specific checks and [examples](../reviews/2026-12-12-threeuses.lean). The next test is [Q235](../research/questions/Q235.md). Can both occurrences of r stay in the same scope? Its new guard has to recover the original term after substituting K I. There is no assumption here that collapse holds or that a counterexample exists.
