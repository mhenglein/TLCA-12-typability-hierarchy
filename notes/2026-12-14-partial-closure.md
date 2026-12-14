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

## First proof

The [relative prefix](../bridge/TLCA12/SpanTestPrefix.lean) binds exactly Q, and the [elimination lemma](../bridge/TLCA12/SpanTestRead.lean) handles any instantiation of Q that fixes the outer variables P. Reinterpreting the local term at f and binding Q only needs an open variable use at each link from some instance of the supplier to the input acted on by the lifted ρ. This [sufficient condition](../bridge/TLCA12/SpanTestLocal.lean) does not assume commutation.

In particular the [equations above](../bridge/TLCA12/SpanTestFactor.lean) suffice. The pointwise equations on type variables imply equations on every constructor by congruence. The comparison can also be carried out separately for each port, using conversion only on the actual two endpoint types. All of this allows arbitrary vertex and port sets and all finite constructor orders. In the [split case](../bridge/TLCA12/SpanTestSplit.lean) set f = h = id when σ fixes P and τ is lifted from P. This covers independent blocks as well as an action on Q mentioning variables in P.

The theorem covers arbitrary given solutions satisfying the stated conditions. It does not yet prove existence of the data for arbitrary commuting substitutions.

## A witness requiring both blocks

Let σ send X to X → X and fix Y. Let τ fix X and send Y to Y → Y. These actions commute. On a single self-loop use

    z : (X → X) → Y ⊢ λx. λy. z (λw. x) : X → Y → Y.

Both specialized endpoints are (X → X) → Y → Y. The program has no ordinary solution since the path to z crosses two abstractions and one application. Binding X and keeping Y free fits the split theorem. Test two stronger statements for these **given types**.

1. No open intermediate at this port advances as in [C316](../research/claims/C316.md). Such an advance would induce one on the common specialized endpoint. By Peng's variable inversion for arrow declarations its domains would be convertible, but their spine lengths strictly increase.
2. No reinterpretation from the open instance criterion can dispense with either the bound block or the free block. If Q is empty, comparing domains would give U ≡ (Uρ → Uρ) where U is the reinterpreted X. If P is empty, comparing codomains would give T ≡ (Tθ → Tθ) for the reinterpreted Y. Repeated substitution in either equality gives a strictly descending chain of natural spine values.

This would distinguish two ways of eliminating a substitution from the same witness. It would leave open whether some other witness always gives a receiving-only solution. The example itself has a receiving-only solution.

[One self-loop](../bridge/TLCA12/SpanTestExample.lean) realizes the proposed declarations at every order. The words on the wiring in this file are immaterial. The comparisons in Common use σ and τ directly. The [two lower bounds](../bridge/TLCA12/SpanTestTwoBlocks.lean) hold even for the local instance test with an arbitrary fitting reinterpretation f. The proof of [arrow rigidity](../bridge/TLCA12/SpanTestRigid.lean) uses Peng's Ranked.var_core on the normal form of the source arrow. A use at an arrow type has no added quantifiers at the root, hence the domains and codomains agree up to conversion.

This gives a strict limitation of open advancement as a test **on a specified witness**, and also of allowing only one block for that test of instances. It does not contradict the characterization by the existence of a suitable witness in C316.
