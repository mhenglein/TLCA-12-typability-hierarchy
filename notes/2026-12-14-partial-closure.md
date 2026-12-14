# Removing a supplier substitution by partial closure

[#298](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/298) follows [C316](../research/claims/C316.md) and [#288](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/288). The target is R, one receiving substitution at the original order, for the same labelling. This is distinct from ordinary sharing and from lowering the constructor order.

## Proposed construction

Write K for the source kind context. Actions apply in written order. Start with σ, τ on K and local types A(v), B(e) satisfying the common conditions of [C300](../research/claims/C300.md), in particular

    A(src e) σ ≤ B(e) τ

for the full variable judgement ≤. In a bounded target context of free parameters P and parameters Q to be bound, choose fitting f, h from K, a substitution ρ on P, and θ on P,Q fixing P. Write ρ⁺ for lifting ρ through Q, so it fixes Q. Aim for

    σ ; h ≡ f ; θ,
    τ ; h ≡ f ; ρ⁺

up to constructor conversion. This plan does not require commutation if the data are supplied. New declarations are ∀Q.A(v)f and ∀Q.B(e)f. Locally act by f everywhere, instantiate the closed inputs at the fresh Q and generalize the output. Act on all links by h. To read the supplier declaration instantiate Q according to θ. Then generalize Q on the receiving side and commute ρ through the binder list. Check capture and unused ports. A bound is required on all free and bound target kinds and on each substitution. The link proof should work even when each link has a different h and θ and only the two comparisons at that port hold.

## Tests and risks

Acting locally by h alone is unjustified. An equation with a composition starting in σ would only match a supplier starting in σ, while the local output would start in h. A common correct translation with no binders uses f = σ ; h and requires σ ; h ; ρ ≡ τ ; h. With σ(X) = X → X and τ(X) = X no finite proper type h(X) can satisfy this equation, by the right-spine inequality. Binding X instead should make the comparison possible. The two-node example of [C313](../research/claims/C313.md) already separates ordinary sharing from R, so that example cannot separate C from R.

First try witnesses where σ can modify just the Q variables and τ is lifted from P. Then generalize to the displayed factorization. For completeness try the first-order case without constructor abstractions. Compare the infinite system σ ; h_(j+1) = τ ; h_j. Arbitrarily long finite chains follow from commutation, but a finite stationary factorization has extra requirements. A negative example for the factorization on one witness would leave C versus R open.
