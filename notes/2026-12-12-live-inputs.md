# One shared first-order binder

12 December 2026 · master thread · A003 · Q166 and Q167 · base `33bc08acd2fc6a3c323a5d2aaec9d4170200121b`

## Question and assumptions

Can one closed declaration ∀F:k.L → R, allowing any first-order kind k including ★, supply both the identity type U and ∀X.X → U? Allow Fω lookups and conversion. More generally ask whether a lookup at ∀X.X → A with closed A forces every exposed arrow to end in A. For the application to #166 keep the unannotated body unchanged. Separate fixed requests from demands that survive retyping.

## Proof outline

1. Use the existing sound Fω constructor interpreter. At proper kind track dependence on a fresh variable by a proposition. A neutral head accumulates dependence from all its arguments. To observe a function, feed it a fresh neutral input.
2. Prove that the substitution for F exposing X on the left is visible on every tuple of proper arguments. First-order kinding matters here. Show that the closed answer A has no such dependence.
3. Normalize R before substitution. If its value shows no dependence, prove that replacing F by any expression gives the same normal body up to conversion. Handle type abstractions and higher-kinded local quantifiers. Check the two sides of the claim separately by using an order-two binder and two first-order binders.
4. Use lookup inversion and explicit first-order derivations to test necessity and sufficiency. Then investigate whether the body needs the two lookups when declarations can change. A fixed-context contradiction alone does not answer #166.

## Checks to run

Build the new files and inspect their statements and axioms. Check inhabited examples and alternative typings through independent review. Run the repository checker, standalone clients and kernel replay on the actual revision. Keep the general question open unless the original raw subject works in one system and fails under all choices in the other, or the general implication is proved.

## Stronger test for Q169

Dependence alone cannot distinguish X → X from X → (X → X). Test the head of the input instead. Under any common prefix, if one instance of L gives the bare proper variable X, mark only X at the root and ignore every arrow and universal. Use this model to show that the argument to F must normalize to the constant returning X. The argument can have unrestricted redexes. Reuse it across different lookups by congruence. For the opposite direction supply the common first-order type directly.

For an order-two control try H at the identity and any closed unary G. The same declaration should answer all ∀X.X → Gⁿ X, including n = 0, by choosing H = λf.fⁿ X. Test reduction in the constructor, equal and unequal outputs and the unchanged closed receiver. An exact restriction on preserving the number of binders would still permit widening the declaration.

## Retyping route for Q170

Read λy.b with an F₁ derivation. Track which subterms may change type. Assign y one quantified argument returning ⊥. Assign each new receiver ⊥ when its surrounding lambda can change type. A spine with either kind of head may take arguments at different types and still supply the old result. In a constrained application keep both children at their old types and reject a bare use of y there. Prove the replay by induction over the actual typing, including implicit type rules. Prove coverage of normal inputs by raw syntax. Transfer the result through ProbeMixed.critical_one with nonempty prefixes and test a rejected body that can still be retyped.

## Reduction for Q171

For a closed lambda V use P = ProjectionGuard.operator V, I = λv.v, K = λa.λb.a. The proposed test is λy.(λz.z P K y) I. At a lambda introduction for V with type A → B, P takes W → (A → B) where W is the type of K. Give z the polymorphic identity type, use it at the type of P, apply to K and then y:A. Replay type operations outside the lambda. In the other direction contract the redex and the identity, remove the projections inside P K and contract V y under λy. Because V is a lambda this last step recovers V exactly. Verify capture avoidance on open terms. Check both occurrence counts and a rejection by Q170 on the unreduced syntax.

## Full list test for Q172

First exclude an empty list. Even a single bare input X is impossible because substitutions cannot change the domain of a closed plain arrow. For a singleton, use Q169 to recover and then replay a template at the requested kind. Realize the two lookups at the same unreduced receiver and add the matching outer quantifier. For longer lists use Q167. Test all cases using actual first-order typings, including an iteration that leaves its input unchanged.

## From the closed input back to the global problem

For Q173 track a specific redex through both children of applications and under lambdas. If its operand is a variable, substitution is just a renaming. Pull the typing back through it with the variable's existing declaration, checking the scope of the original even for unused arguments. Lift the argument to arbitrary surrounding type operations. A critical term must therefore avoid this redex everywhere. Combine with the known exact restorations for one use and closed erasure. Select a redex with no redex in either child.

For Q174 start with a closed paired lambda failing every singleton. Descend along ordinary beta steps while the failure persists. Strong normalization of its actual typing permits this. The first term where all immediate contractions fit must still be nonnormal by C195. Recover the original paired witness by subject preservation from the starting typing and use C189 for two positions. Any easily reversible redex would also recover a singleton. Check the resulting restriction against the exact test in C196.

## Q175 and enclosing binders

The operand of an innermost contraction is normal. Count the surrounding lambdas at that position. Inside the operand, distinguish variables bound by those lambdas from variables bound inside the operand and variables free in the whole program. If none in the first group heads an application, use the actual surrounding types, and ⊥ everywhere else. Show that the operand then has some type and each application can have ⊥. Reinsert an unused parameter at that type, or substitute a variable at ⊥ for every copy. Lift this construction to the entire program under the original local declarations. An application headed by a protected variable is a possible obstruction, not evidence of failure.

## Results and handoff

All proposed implications in Q167–Q175 have checked proofs. The initial one-position exclusion alone left the empty case untested. C197 now proves the full minimum from zero upwards. The two fixed-result examples stop giving lower bounds once the receiver is allowed to change. A negative syntactic test is also insufficient. The encoded self-application provides a positive singleton outside that test.

- [One-binder lookups](../research/claims/C191.md), [bare inputs](../research/claims/C193.md), [one high declaration](../research/claims/C194.md) and [the exact numerical minimum](../research/claims/C197.md) address the prescribed receiver. Q004 still needs a replacement that the original supplier can inhabit.
- [Normal inputs](../research/claims/C195.md), [one-redex encoding](../research/claims/C196.md) and [last failing reducts](../research/claims/C199.md) address Q166. The two reductions have different uses. The one-use encoding itself cannot be a last failure.
- [Variable restoration](../research/claims/C198.md) and [protected calls](../research/claims/C200.md) apply to the full problem. The remaining alternatives are necessary conditions. The [clients and review](../reviews/2026-12-12-live-inputs.md) show why they cannot by themselves certify a failure.
- Next try [Q176](../research/questions/Q176.md). For Q162 the outstanding point is still the choice of a compatible declaration across alternative typings. The [1993 predicate](../sources/ghr93.md) remains unverified. The proofs above do not use that predicate.
