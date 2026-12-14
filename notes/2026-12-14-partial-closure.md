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

## Candidate proof of factorization at order zero

**Provisional.** This section is a mathematical argument under test. None of the completeness argument below has passed formal or independent review. It concerns commuting **first-order** substitutions, not higher-kinded substitution.

Represent types by finite trees over variables from a finite set K. Arrows are binary constructors. A universal is unary and bound occurrences are leaves with de Bruijn distances. These distances can be treated as constants because substitution replaces free leaves by trees closed with respect to local binders. At order zero there are no constructor applications or abstractions in a fitting type. Commutation is then syntactic, by uniqueness of normal forms.

### A constraint on opposite cycles

Use increasing time for the direction of τ relative to σ. Within large finite windows put T at time j equal to T σ^(N−j) τ^(N+j). Write δ for σ τ. Identify two time-indexed terms when these images are equal for all large N. Equality at equal times is thus eventual equality after δ. A shift of all time coordinates preserves equality in both directions by postcomposition with bounded powers and enlargement of the window. We have σ(X) at time j+1 equal to τ(X) at time j. Equal composite nodes have the same constructor and corresponding children equal because the finite-window images are trees. All these statements persist for fixed positions of subtrees.

Suppose a time class T contains a proper occurrence of itself at a later time by d > 0 along a fixed nonempty downward address p. After applying a common power of δ, this says, for S = σ^d, R = τ^d and a finite tree D,

    (D S) at p = D R.

Here D is a delayed copy of T. Claim that D, after another delay, has D S^a = D R^b with b > a ≥ 0. Inspect H_i = D R^i on the infinite address ppp…. Every H_i must end on this address at a free variable. Otherwise that address could not extend through p^m in H_i S^m for large m. Yet the subtree there is H_(i+m), by commutation and induction.

Record the variable and the depth modulo |p|, where |p| is the length of the address. Choose i < j with identical records, possible because there are finitely many variables. The depths are nondecreasing, so write them l and l + a|p|. Call the variable Z. In H_j S^a inspect the position at depth l + a|p|. It carries Z S^a. Removing the first a copies of p, the remaining position in H_(j+a) has depth l and carries Z R^(j+a−i) by comparison with H_i. Therefore Z S^a = Z R^(j+a−i). The exponent on the right exceeds a. This equality passes to Z S^m, hence to its subtree H_(i+m) whenever m|p| ≥ l, using the same address. It thus holds on a delayed D. The case a = 0 is allowed.

This power identity passes to any time class reached by following child edges, after sufficient common delay. Indeed applying powers to a composite commutes with taking its fixed child. Equalities of time classes only require finitely many shifts and delays along a fixed path. Consequently a cycle with positive time displacement cannot reach one with negative displacement. At a descendant U on an opposite cycle, arrange by delay that U σ^A = U τ^B with B > A ≥ 0 and that U τ^q properly contains U σ^q for q > 0. Then U τ^(Bq) properly contains U σ^(Bq) but equals U σ^(Aq). This contradicts monotonicity of size under first-order substitution. Interchanging σ and τ rules out the reverse order too. Zero-displacement cycles already contradict finiteness of a window.

### From time classes to a finite substitution

Consider only the finitely many subterms in the two lists of images and the free variables, at all times. Quotient equal time classes by shifting together. Each orbit represented by a composite has ordered child orbits with integer time offsets, determined independently of the representative up to periods. If a class has nonzero period, it passes that period to every child. A periodic class cannot reach a cycle, since traversing the cycle a multiple of the period times would produce a proper subtree equal to the original class. Treat such acyclic parts as constant in time. Every cycle passes through a variable orbit. Along paths avoiding variable orbits one follows strict subterms of any chosen original representative.

For each variable orbit with a composite representative, use that representative to write its value as a fixed tree whose leaves use variable orbits at prescribed integer offsets. Stop at free variables. Because this whole representative equals a free variable after substitution, it has no unbound local indices. Retain all graph dependencies through the intervening composite nodes for the consistency check. Distinct representatives have equal top symbols and matching child classes, so expanding through their finite initial composite portions gives the same equation. An unforced variable orbit may be given a fixed closed type.

Each orbit reached from a positive cycle can reach only positive cycles or acyclic tails. Similarly for negative cycles. Orbits reached from both sides are acyclic downstream and can be evaluated once as constant trees. On the remaining negative side every cycle has strictly negative total offset. Choose finite thresholds so the equation at coordinate j above its threshold only needs values down to a fixed finite lower cutoff, and recursion terminates there. One simple choice is a common threshold 0. Unfold the equation at j ≥ 0 until reaching a variable at negative time. Termination follows because removing repeated cycles shows the total offsets of all sufficiently long walks tend uniformly to minus infinity. Only finitely many negative coordinates are needed for that boundary. Make each such boundary value a separate fresh free parameter. Define ρ by advancing these parameters one step, using the already computed value at 0 for a parameter at −1. Then evaluation at j+1 is exactly applying ρ to evaluation at j. On positive cycles reverse time and use fresh variables of Q and the instantiation θ instead. Acyclic upstream orbits may combine the two blocks. Evaluate by finite recursion into the solved portions. Shift the cutoffs sufficiently far in both directions to cover all required initial positions and offsets, including both sides of every link at times 0 and 1.

In the resulting assignment the value of a mixed tree at any one layer is advanced on its P leaves by ρ and retreated on its Q leaves by θ. For the factorization take h(X) to use the P part at time 0 and the Q part at time 1, leaving the common initial structure fixed. At a link the values of σ(X) at time 1 and τ(X) at time 0 coincide. Recover f(X) by taking the P part of σ(X) at time 0 and the Q part of τ(X) at time 1. Check this last reconciliation at the first descent into a solved component. In particular, identities crossing from one side to the other must consist of time-constant subtrees. This is the part needing the most careful formulation.

### Remaining checks

Prove the last construction by evaluating whole classes at **two independent times**, one per block. At time pair (i,j) expand mixed classes with every offset added to both coordinates. On negative components use only i and on positive components only j. Time-constant classes ignore both. Then the equality of σ(X) at (i+1,j+1) with τ(X) at (i,j) is structural. The substitutions satisfy that ρ increases i and θ decreases j. Consequently h is the evaluation at (0,1) and f is evaluation of σ(X) at (0,2), equivalently τ(X) at (−1,1). This gives σ h = f θ and τ h = f ρ. Check periodic classes, contexts under quantifiers, input positions, graph well-foundedness and conversion of the original actions before drawing any conclusion for C versus R.
