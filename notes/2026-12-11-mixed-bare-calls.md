# Passing a bare supplier to a free variable

Starting from `8408286`, Q121 still allowed critical calls that both apply their variable and pass it as an argument. The Q124 hypothesis asks whether the second use can force an incompatible declaration when its consumer has the free-variable type ⊥. In the test case `h (x I) x`, the last x can receive a type unavailable from its usual declaration. The aim is to preserve the same final result by changing the type used for h.

## Construction

Track the depth of the binder for x. A direct call on x uses its usual I or K declaration. At a call `f x` headed by a free variable, first restore f and its prior arguments. Retype the free head at the arrow type which accepts x's declaration and yields the required result. Track outer declarations through ordinary lambdas and type generalization. Replay the full trailing spine. [Exact proof](../research/claims/C150.md)

## Checks and limits

Use a result that begins with ∀ and a K call with a trailing argument. Distinguish a free head from a newly lambda-bound head and from x itself. The positive proof allows any target typing of the reduct. The hypothesis on outer declarations gives no arbitrary fixed-context equivalence. [Standalone Lean client](../reviews/2026-12-11-mixed-calls.lean) · [Remaining question](../research/questions/Q121.md)

## Arbitrary operands

For Q125, drop the restriction to I and K and require every x to be an argument to a free-headed call. Choose one type P of u, possibly with free term variables. At each such call, choose P as the consumer's domain. The proof lifts the open u through each binder and replays every trailing application. At a positive use count, a marked occurrence supplies P in the outer context. At zero uses, u must still type independently. A concrete open supplier is `λz.(I I) h`, passed twice beneath a lambda. Its contractum still has a redex. [Exact statement and consequences](../research/claims/C151.md) · [Standalone Lean client](../reviews/2026-12-11-free-arguments.lean)

The new syntax condition applies to uses of a raw term variable. The coauthor described a condition on occurrences of higher-order type variables in a derivation. Their relationship is unknown. [1993 source audit](../sources/ghr93.md)

## Fixing the consumer

For a test that forces actual requests, fix the first two domains of h to the incompatible identity types U and V. The reduced `h I I` has an F₁ typing. Inverting any typing of the original `(λx.h x x) I` forces a single declaration of I to serve both types. This is impossible even in Fω. A third argument `x y` preserves the conflict. Replacing both free declarations by ∀A.A restores the original at the displayed result in each case. [The two fixed judgments](../research/claims/C152.md) · [Review](../reviews/2026-12-11-mixed-use-review.md)

The next open test concerns a local consumer whose declaration is constrained by the rest of the program. A failure with free declarations fixed does not settle it. [Q121](../research/questions/Q121.md)

## A local consumer that does work

For Q127, replace the fixed consumer's two bare requests by one asymmetric bare request V and one actual call at T. Giving the shared identity the type ∀A.∀F.(∀Z.F Z)→F A recovers both judgments. A closed term lets the consumer be bound under x and makes any number of calls. The distinction is visible in Lean because this same declaration cannot supply a bare U. [Proof](../research/claims/C153.md) · [Standalone client](../reviews/2026-12-11-applied-identity.lean) · [Next obligation](../research/questions/Q128.md)
