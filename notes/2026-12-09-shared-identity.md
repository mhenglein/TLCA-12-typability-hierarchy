# Repeated uses of one identity declaration

9 December 2026. Starting revision `80b3bafe9b6766be9e5e4a36e7b9676b9f97ac66`. This investigation concerns the same-term lowering route in issues 4 and 56. The finite-input producer proof and the shared-declaration proof were developed in parallel. [Research question](../research/questions/Q004.md) · [Proof review](../reviews/2026-12-09-shared-identity.md)

## Exact question

Several calls to a term variable share its declaration. If that variable receives I = λx.x, which collections of calls can one first-order declaration serve? When can all the replacements be used in a single proof of the original application?

## Method

Start with a simple typing of the term obtained after substituting I for z. Each inserted I has some type B→B. Reverse the substitution under binders and give z the one declaration U = ∀X.X→X. Then try to falsify the same argument for a polymorphic result. The identity can individually inhabit both U and U→(U→U). A variable at U cannot have the second type. This directs the question to all possible source declarations P that type I. [Simple case and counterexample](../research/claims/C064.md)

Classify such a P before inspecting any of its calls. At an arrow, respectively, the endpoints can be forced equal up to conversion, or the domain can be forced to start with a quantifier, or the result can be forced to do so. Each alternative survives variable lookup and instantiation. The last two are impossible at A→A for a bare type variable A. Hence one such call implies equal endpoints for every use of P. [Full argument](../research/claims/C066.md)

For the positive direction, normalize the requested type and reconstruct the original lookup from U. This suggests an exact test on a given P, even without a preceding atomic call. Finally replace variable subproofs in the source typing. Check high instantiations at a variable, at two occurrences of one binder, and at an application. [Lookup reconstruction](../research/claims/C067.md) · [Exact decision](../research/claims/C069.md) · [Program theorem](../research/claims/C068.md)

## Results and limits

The simple-reduct result allows any finite number of copies, including zero. In the finite-input producer problem, the original term keeps its exact independent F₁ scheme along the checked reduction paths. The two-input control uses its bound argument twice and the three-input control includes an erased binder. [Producer proof](../research/claims/C065.md)

For the shared-declaration problem, a failing test rules out U as a direct replacement at P. An inadmissible trace can still describe a term with another F₁ typing. The general conjecture concerns the existence of a typing for the raw term. The 1993 announcement imposes a condition on a derivation. We have no verified identification of that condition with these predicates. [Source audit](../sources/ghr93.md)

## Next question

Can a higher-order instantiation on a computed expression be moved to its contributing variables, or eliminated some other way, while retaining one declaration per shared variable? An arbitrary answer must handle terms where the producer is not I. [Open issue 4](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/4)
