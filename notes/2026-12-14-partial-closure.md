# Removing a supplier substitution by partial closure

[#298](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/298) follows [C316](../research/claims/C316.md) and [#288](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/288). The target is R, one receiving substitution at the original order, for the same labelling. This is distinct from ordinary sharing and from lowering the constructor order.

## Result and corrections

The [paper](../paper/disjoint-actions.tex) and [C322](../research/claims/C322.md) through [C327](../research/claims/C327.md) give the final argument and its scope. At order zero every commuting pair can be replaced by a receiving substitution alone, on arbitrary wiring. At positive orders we prove sufficient conditions. See the [review](../reviews/2026-12-14-disjoint-actions.md) for verification. The entries below record successive stages. Their provisional status statements refer to those stages.

**The proposed quotient graph argument is unproved and wholly superseded.** Finitely many original subterms need not give finitely many time classes. The sketch did not justify all representative choices, recursion through mixed parts or the passage of powers to shifted descendants. The proof uses fixed addresses after two independent delays, then a single relation of finite evaluations. A return to a failing variable strictly reduces a natural distance to a cutoff, so there can be no infinite sequence of failures on a finite alphabet. There is no graph construction to justify. Only names in f need be retained, since names outside f are never arguments to the boundary actions in either equation.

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

## A shorter candidate construction without a quotient graph

The following refinement is still provisional. Write T ⊒ₖ U for a delayed containment. For some naturals l, r with l+k, r−k nonnegative, T σ^(l+k) τ^(r−k) contains U σ^l τ^r at a specified address. This is T at time zero containing U at time k. Enlarging l and r preserves it. Composition concatenates addresses and adds offsets. Empty address gives time equality. Following a nonempty address is strict. A nonempty self-containment cannot have offset zero.

Say a tree has a positive future if it can reach a positive cycle by such containments, and similarly for negative. A tree on a cycle has only the corresponding future, by the power argument above. If a tree has either future it cannot be equal to itself with a nonzero shift. Indeed, a period passes to the descendant on the cycle by following the same address. A nonzero multiple of the cycle displacement would then be a period and give strict containment at zero displacement. Hence for each variable there is at most one offset witnessing equality to a given tree with a future.

Evaluate a tree T at two integer times i,j. Cut with a P leaf if T has only negative future and T equals a variable x at offset k with i+k below −M. Choose a pair (x,i+k) from the set of such pairs by a fixed choice on sets. Dually cut with a Q leaf if T has only positive future and j+k exceeds M. These choices are invariant under replacing T by a time-equal tree and shifting both coordinates accordingly. Choose M large enough to forbid cuts at any subterm of the two action lists at the finitely many times needed for the final equations. This uses the uniqueness of offsets above. Initially allow infinitely many possible leaf labels.

Otherwise expand **any** composite equal at some shift, recursing into its children with both times shifted. Bound indices are rigid nullary symbols. If no composite is available use a fixed closed type. Top symbols of two expansions must agree and corresponding children are time-equal. By induction on successful finite evaluations their answers agree. Their existence also needs proof. If evaluation failed, expanding a composite spelling and following a failing child through that finite spelling would lead to a failing variable. Every failing variable has an expansion and hence a strict descendant that is a failing variable. Iterate. Some variable occurs infinitely often. Two visits give a nonzero cycle, so this variable has only one future. Between any two visits the shift has that same strict sign. This contradicts the cutoff in that direction. No choice of a finite graph or termination estimate is needed.

Increasing i by one preserves every Q cut and cannot introduce a P cut. Apply a substitution to P leaves which sends (x,l) to the evaluation of x at (l+1,0). At a P cut no positive future is reachable, so the second coordinate is irrelevant and the image contains no Q. Induction on a successful evaluation now gives exactly evaluation at (i+1,j). The dual substitution on Q decreases j. The desired equations follow at the two time pairs in the preceding section. Only the finite set of leaves used for f is needed in the domain of the two actions. Reindex those leaves into finite contexts and send any others uniformly to a fixed closed type, taking care to use the same replacement in h. All evaluations of proper types must be proper, since the actions preserve and reflect scope at every binder depth.

The strict opposite-cycle obstruction and this cut construction are separate obligations. The second only assumes absence of reachable opposite cycles. This suggests a possible characterization for equations outside the commuting case, which we have not investigated.

### The repeated-address lemma

[Tree.unequal](../bridge/TLCA12/SpanTestPower.lean) now passes strict Lean, pending audit and review. On any finite alphabet, suppose S,T commute on first-order trees. If D S contains D T at one nonempty address, there are a < b and m with

    D T^m S^a = D T^m T^b.

The proof does not need a comparison of depths for every consecutive pair of visits. Among the recurring marks (variable and residual prefix), use a visit with the least number of complete address copies, then any later visit with the same mark. The proof uses only Init. This is the strict-cycle ingredient. It does not yet give a factorization.

### Comparing directions by power identities

[Loc.noOpposite](../bridge/TLCA12/SpanTestPeriod.lean) now passes strict Lean. We use a simpler test in place of the two future predicates. Write Bias(σ,τ,T) if for some 0 ≤ a ≤ b with b positive, every sufficiently delayed image D of T has D σ^a = D τ^b. Here the two delays σ^i τ^j may vary independently above a common threshold. One equality for a particular delay suffices, by commutation. The test passes to all descendants, even when time shifts occur. A positive strict cycle implies Bias by the unequal-powers lemma. It excludes the reverse Bias by the size inequality. A nonzero period implies both tests. Thus exactly one true test suffices to allow cutting in its direction, with unique offsets and no risk of needing an opposite cut below it.

Addresses are explicit in [Loc](../bridge/TLCA12/SpanTestWindow.lean). They support [composition and cancellation](../bridge/TLCA12/SpanTestLocation.lean). [Bias](../bridge/TLCA12/SpanTestBalance.lean) passes to every descendant, and [the obstruction](../bridge/TLCA12/SpanTestDirection.lean) applies to any proper self-occurrence. This also covers the degenerate stationary case, in which a renaming period may be present but gives no strict cycle. Pending review and audit. The evaluation, representation in finite contexts and connection with System F remain to be proved.

### Finite evaluation

[Totality](../bridge/TLCA12/SpanTestTotal.lean), [agreement](../bridge/TLCA12/SpanTestAgree.lean) and preservation of scope now pass strict Lean. Failure would imply an infinite sequence of failing variables related by proper delayed occurrences. On every return to a variable, its [distance to the cutoff](../bridge/TLCA12/SpanTestDescent.lean) strictly decreases. The same finite-colour argument as in the repeated-address theorem rules this out. No effective test for the limits or the boundaries is asserted. The choice of a boundary name depends only on the set of admissible variable and time pairs. Hence a change of spelling and the matching shift leave the answer unchanged.

Time shifts must still be realized by actions on the two blocks, the infinitely many possible names restricted to finite support, and the result connected to System F. These are branch results awaiting audit and review.

### Tree factorization

[Tree.factor](../bridge/TLCA12/SpanTestTreeFactor.lean) now passes strict Lean on the branch. It takes a commuting pair of endomorphisms on finite trees with a finite source alphabet and no escaping indices in either list of images. It produces f, h and actions on **disjoint** blocks satisfying the two equations, with all images well scoped. The possible names in each block are still indexed by a variable and an integer.

[Purity](../bridge/TLCA12/SpanTestPure.lean) makes the opposite time irrelevant under either bias. The two [boundary actions](../bridge/TLCA12/SpanTestActions.lean) raise the free coordinate by one and lower the bound coordinate by one [respectively](../bridge/TLCA12/SpanTestShift.lean). For a common [large threshold](../bridge/TLCA12/SpanTestLimit.lean) the evaluation at (0,1) distributes over all the original images. Setting h(x) equal to the evaluation of x at (0,1) and f(x) to that of σ(x) at (0,2) gives the equations. The argument is classical and makes no efficiency claim.

Remaining steps are a finite representation of the names and identification of the original types and conversions at order zero. No general conclusion for typed labellings is recorded here yet.

### System F

The [typed theorem](../bridge/TLCA12/SpanTestZero.lean) now passes strict Lean, pending full review and replay. With a finite kind context bounded by zero and fitting substitutions commuting up to constructor β on all proper types, [zeroFactors](../bridge/TLCA12/SpanTestZero.lean) produces the factors. Hence **Two G p 0 iff One G p 0** for every wiring and partial labelling. There is no finiteness requirement on the vertex or port sets. Each individual vertex still has only finitely many ordered slots.

The [source representation](../bridge/TLCA12/SpanTestSource.lean) of a fitting type uses no applications or type-level functions. [Faithfulness](../bridge/TLCA12/SpanTestFaithful.lean) distinguishes free names and local indices. [Commutation](../bridge/TLCA12/SpanTestSpell.lean) uses Peng's normal-form uniqueness on the composite images of the variables. For the target, take one finite list of the names occurring in all f(x). Allocate two copies of the list. Interpret every unlisted name as the closed type ∀X.X in h and the action images. Neither action needs to respect an unlisted leaf as an input because both are applied just to f(x). [The finite equations](../bridge/TLCA12/SpanTestImplement.lean) use the same interpretation on each side and pass unchanged under the binders.

Next combine this with the uniform word classification and the existing two tests. In particular this result would leave only three possible conditions per wiring at order zero. Positive orders remain open.

### Comparing entire classes

At order zero [three](../bridge/TLCA12/SpanTestClasses.lean) reduces uniform words to O, R and U. [Implication](../bridge/TLCA12/SpanTestImplication.lean) compares two uniform tests even over different alphabets. Write H for bounded incoming lengths at each vertex, S for no two consecutive edges, P for receiving word a prefix of sending word and Cmp for compatibility. For a transfer from a source test to a target test the exact conditions are

- in the absence of H, P at the target implies P at the source,
- in the absence of S, Cmp at the target implies Cmp at the source.

[Two total normal labellings](../bridge/TLCA12/SpanTestTests.lean) witness every failed implication on a given wiring. These are the earlier two-node family (or identity if H holds) and the earlier two-step test. The [minimum number](../bridge/TLCA12/SpanTestMinimum.lean) of individual yes-or-no labelling tests needed to detect every failed implication is zero if S, one if H but not S, and two otherwise. The lower bound allows arbitrary partial tests. These assertions do not give a decision procedure for typing individual programs.

[Positive local orders](../bridge/TLCA12/SpanTestLocalOrder.lean) are allowed if every parameter in the common context has kind ★ and both actions fit order zero. A higher-order action on a higher-kinded parameter is outside the argument. All 48 modules passed strict serial Lean at this stage. Final audits, independent review and integration pending.

## Two exploratory tests at positive order

These calculations are on paper only. Neither separates the typing classes.

1. At the unary kind, the identity and the substitution sending F to λX.F X commute. They coincide after application at a proper type. Bare F and λX.F X have distinct β-normal forms. Equality at all fully applied observations cannot in general be substituted for conversion at a functional kind. This pair itself factors with only free parameters, f and h the identity, and ρ the second action.
2. Let H and F be unary. Write a ⋆ b for λX.a (b X). Fix H and send F to H ⋆ F under σ and to F ⋆ H under τ. Associativity up to β gives commutation. Use free unary parameters U,V and a unary parameter W to be bound. Take f = h with H sent to U and F sent to W ⋆ V. Let ρ fix U and send V to V ⋆ U. Let θ fix U,V and send W to U ⋆ W. Then σ h = f θ and τ h = f ρ up to β. This works even though both actions change F. Here θ mentions a free parameter, as permitted by the partial closure theorem.

The next question is whether arbitrary higher-kinded actions always allow partial closure. Failure of a specific factorization would still leave open retyping with new declarations.
