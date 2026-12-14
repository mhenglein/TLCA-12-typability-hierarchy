# Shared arrow patterns at the two ends of a substitution test

## Current result

The [exact criterion](../bridge/TLCA12/PatternCriterion.lean) is now recorded in [C330](../research/claims/C330.md) and [C331](../research/claims/C331.md). See the [standalone paper](../output/pdf/shared-patterns.pdf), [LaTeX](../paper/shared-patterns.tex) and [review and replay record](../reviews/2026-12-14-shared-patterns.md). It covers arbitrary finite graphs of the form below, finite lists of visible patterns and the equivalent variable test. No strict zero return is necessary and sufficient at every positive constructor order. At zero, all strict returns connected by a strict descent must also have the same sign. Thus there are exactly three possibilities. No order works, every order works, or precisely the positive orders work. The historical proposals below led to this proof. Only the direct construction is used.

The sections below retain the hypotheses, discarded approaches and intermediate status at each stage. For follow-up work see [#302](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/302).

## Question

Fix a finite list of pairs of binary arrow trees over proper-type holes. Fill every occurrence of a hole with the same type in a common finite context. Allow one substitution σ on the left and one substitution τ on the right. They must commute up to constructor β at every proper type. At which constructor orders can all pairs agree? One exposed arrow judgement on a variable can enforce these equations, by pairing the two lists under arrows. No local term choice can erase a hole. This strengthens #298 by specifying the permitted form of a new declaration. Failure here need not persist for unrestricted declarations.

## First check

The pattern on one variable in [#300](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/300) imposes

    Aσ = Bτ → Aτ
    Bτ = Bσ → Bσ.

At zero it contradicts [C324](../research/claims/C324.md). At one set B = X and A = F X. Let τ duplicate X and fix F. Let σ fix X and map F to λU.(U → U) → F (U → U). These are disjoint. The two equations follow by β. The [example proof](../bridge/TLCA12/PatternTurn.lean) tests the judgement with both holes and both actions existential.

## Proposed criterion

Give each subexpression a vertex. Put a link of weight 1 from the left root to the right root of each pair. Add reflexive links, reverse with negated weight, compose by adding weights, and put a link of the same weight between corresponding children of two linked arrows. A walk may traverse links or descend into a child at weight zero. Call a closed walk strict if it descends at least once. A walk can use a link any number of times in either direction.

1. A strict closed walk of total weight zero should exclude every order. It would force a finite normal form to contain itself strictly through exposed arrows.
2. A strict closed walk of positive weight from which one can reach a strict closed walk of negative weight, in either order, should exclude order zero. This follows the repeated-address proof for arbitrary signs.
3. Conjecture that the first obstruction is complete at order one and above, and the two together are complete at zero.

Test an equivalent finite graph in which each connected class of links has one representative. A nonzero period in a class passes to children. Any strict cycle downstream could be repeated to obtain a multiple of that period and hence a zero strict cycle. Assign acyclic parts constant finite trees. For every other class, shifts to its representative are unique. Retain child edges with induced shifts. Within a strongly connected component all cycles must have the same strict sign, since oppositely signed closed walks based at one point would yield a zero one. Test retiming along shortest paths in that sign. This should make every internal edge delay nonnegative in the chosen orientation and leave the zero edges acyclic. Treat earlier components first. Change the offset of a whole new component so all outgoing edges to earlier ones have positive delay in the new orientation. Eliminate zero delays by substitution and long delays by extra proper-type variables. Recover original times by a common large delay. For the order-zero proof handle the acyclic vertices above both signs separately.

## Equations organized by level

First solve this precise intermediate problem. Each variable v has a sign and a natural level. A positive equation reads

    A_v σ = D_v((A_w τ)_w),

where D_v is an arrow expression over the holes. Negative equations exchange σ and τ. Each dependency w has level at most the level of v, strictly less when the signs differ. The expression need not contain v. Repetition is allowed. The first test has one change of sign. A three-level example with two changes is

    Xσ = Yτ → Xτ,    Yτ = Zσ → Yσ,    Zσ = Zτ → Zτ.

An independent calculation gives a solution with unary constructors only. Put d(U)=U → U, Z=W, Y=G W, X=H Y. Set σ W = d(W), σ H = λU.(d(W) → U) → H (d(W) → U), τ G = λU.d(U) → G (d(U)), fixing all other variables. This refutes the proposed lower bound by number of changes.

For arbitrary levels use one fresh function F_v per vertex. Give each function as many proper arguments as there are vertices. Define A_v as F_v applied to all the A_w at strictly lower levels, filling the other slots with a fixed closed type. Only σ changes positive heads, only τ changes negative heads.

To reconstruct A_w τ from arguments U standing for A σ, take an expression T_w(U). At negative w use D_w(U). At positive w use F_w on the recursively reconstructed values at strictly lower levels and fill the other slots with the closed type. At a positive v define the image of F_v under σ by abstracting U in D_v((T_w(U))_w). This body uses only positive heads. Define τ dually. Commutation is immediate. Prove the equations by induction on levels. At a positive v all argument slots read by the body are strictly below v, even when D_v uses a positive vertex of the same level. A negative occurrence in D_v is strictly lower, so its equation can already be used. The test uses only ordinary type arguments. A first idea abstracted over functions of the opposite sign themselves and raised the order at every change of sign.

This is a proof plan. The weighted reduction, parameter discipline and correspondence to the typed calculus need formal verification, counterexample checks and review.

## A direct construction avoiding retiming

An alternative is to compile the linked system straight to the levelled rules. In the following proposal, positions are pairs (v,t) of a vertex and an integer time. A link x ≃ₖ y identifies (x,t) with (y,t+k). Assume no strict zero return. Two strict returns at the same vertex cannot have opposite signs, since repeating each an appropriate positive number of times would give a zero return. A period at a vertex with a strict return similarly leads to a zero return. Consequently there is at most one link shift between a given pair of vertices if either has a strict return.

Choose M larger than the absolute values of all such link shifts plus one, possible by finiteness. Evaluate (v,t) as an arrow expression in names of the form (w,j) as follows.

1. If a linked representative (w,j) has a positive strict return and j > M, stop at its name. Dually use j < −M for a negative return. Choose from all eligible names by a fixed choice on sets. All have the same sign. The choice is invariant under replacement by a linked representative.
2. Otherwise unfold any linked arrow and evaluate the children at that representative's time. With no such arrow use a fixed closed type.

Choice of arrow does not matter by cancellation and induction on a successful evaluation. Failure would force an infinite sequence of failing children. Some vertex recurs infinitely often, with times strictly increasing or strictly decreasing according to the sign of its returns. Eventually the vertex itself forces a cut. Thus evaluation E(v,t) is total. The use of a repeated vertex here differs from the unproved finite-quotient sketch in the earlier working note for #298.

Make a positive rule at each positive cut name (v,t), setting its σ-image to E(v,t−1) under τ. Dually set the τ-image at a negative cut to E(v,t+1) under σ. The rules have levels by counting reachable vertices. Every dependency goes down a walk and opposite signs force a strict drop, since a path back could create opposite returns based at one vertex. If no opposite return is reachable, the right sides use only the same sign and ordinary proper parameters suffice.

For the actual equations only finitely many such rules are needed. Compare E(v,t+1) under σ with E(v,t) under τ. A positive cut at t+1 or negative cut at t supplies this equation immediately by its defining rule. Any other cut would force a cut at the other time in the direction just treated. With no cut, unfold the same arrow at the two times and use induction. The only necessary comparisons start at t=0 and the set of vertices is finite. Collect the finitely many obligations and the finitely many names in both sides. Any name without an obligation can have the identity rule. This avoids a global closure assumption on the names.

Set A_v to E(v,0) in the resulting assignment. No initial vertex is cut at zero. Arrow definitions hold by unfolding, and a weight-one link v to w identifies E(v,0) with E(w,1). Now use the comparison at w. The argument suggests an exact dichotomy at zero and a collapse at one for this class of shared patterns. Test the treatment of unmatched vertices, periods, the order-zero solver and the translation of a list into a single judgement. No conclusion yet for general variable judgements in which an endpoint need not expose an arrow.

## Reducing to finite obligations

An even smaller restriction suffices. On the finite list of left sides required by the comparisons, keep only those names everywhere, including on every right side. Replace other names by the fixed closed type throughout the assignment. Every retained rule now holds for this padded assignment irrespective of the omitted rules. [Clip](../bridge/TLCA12/PatternClip.lean) and [Fragment](../bridge/TLCA12/PatternFragment.lean) use this method. It handles the empty list.

The scratch proof now uses [finite arrow expressions](../bridge/TLCA12/PatternShape.lean) allowing one fixed closed type in the internal rules. [Recovery by levels](../bridge/TLCA12/PatternCheck.lean) is on applicative expressions with proper-type arguments. [Compilation](../bridge/TLCA12/PatternCompute.lean) verifies a β-conversion for the entire list of actual arguments. [Commutation](../bridge/TLCA12/PatternOperators.lean) holds on bare kinded variables, so no η law is required. [One](../bridge/TLCA12/PatternLayer.lean) and [zero](../bridge/TLCA12/PatternFlat.lean) give the two upper bounds for these rules. The final argument combines these results in [C328](../research/claims/C328.md).

## Sufficiency in Lean

The [graph formulation](../bridge/TLCA12/PatternGraph.lean) permits any relation of forks and any relation of requests on a finite set of vertices. A fork (x,a,b) requires the type at x to be the arrow of the types at a and b up to conversion. A request (x,y) equates the σ-image at x with the τ-image at y. The [solution](../bridge/TLCA12/PatternSolution.lean) includes the common finite kind context, types, actions, order bounds and commutation on all proper types.

The [direct proof](../bridge/TLCA12/PatternSufficient.lean) passes strict Lean. Absence of a zero strict return suffices at order one. With agreement of signs on all strict returns connected by a strict descent it also suffices at zero. In particular we do not need to produce a quotient graph or retime the equations. [Evaluation](../bridge/TLCA12/PatternEval.lean) uses a threshold only to keep time zero uncut at each original vertex. It may already stop at time one. [Comparison](../bridge/TLCA12/PatternCompare.lean) includes this case. Repeated names in [the support list](../bridge/TLCA12/PatternSupport.lean) are harmless. [The height](../bridge/TLCA12/PatternReach.lean) counts the reachable vertices with repetitions according to the supplied enumeration. This count decreases on every change of sign.

The remaining obligations at this stage were the converse implications, surface patterns, one-variable judgement and limits of the criterion.

## Visible patterns and sharp bounds

The [surface problem](../bridge/TLCA12/PatternForm.lean) has a finite list of pairs of finite arrow trees over arbitrarily many possible hole names. Sharing uses the same name everywhere. A subexpression is a [graph vertex](../bridge/TLCA12/PatternPairs.lean). [One actual variable judgement](../bridge/TLCA12/PatternTest.lean) between visible patterns gives exactly the same existence test as conversion, including the case of a bare hole. For the bare case only existence is equivalent. Arrow inversion need not hold on the given declarations. Any nonempty list can be [collected](../bridge/TLCA12/PatternCollect.lean) in one such judgement. The common tail can repeat any pair already in the list, with no fresh name.

[One name](../bridge/TLCA12/PatternUniformIff.lean) cannot separate constructor orders. In fact a list over one name works exactly when one common arrow tree can be inserted at every occurrence of that name on one side to get the other side literally. Use the normal forms of the two images of that name. A first encounter with a leaf in either pattern makes one image an arrow tree over the other. Plugging a finite type into trees on a single letter is injective by height. The resulting factor must work on every pair in the list.

For a single variable use with fewer than four visible arrows in total, [order zero suffices whenever any order works](../bridge/TLCA12/PatternSize.lean). With two leaves on one side, distinct names allow independent instantiations. For a repeated name and three leaves on the other side, the repeated image has to match an arrow and a leaf. That leaf cannot be either child of the arrow by normal-form height. Otherwise a direct proper-type assignment works. [The example](../bridge/TLCA12/PatternMinimum.lean) attains four arrows and two names simultaneously. This cost counts the visible pattern syntax, leaving the fillings and actions unrestricted. The terms have one variable node. These bounds do not measure the smallest closed term in Peng's endomorphism hierarchy.

See [C332](../research/claims/C332.md) and [C333](../research/claims/C333.md) for the final statements.

## Necessity and the sharp list cost

For the [all-order obstruction](../bridge/TLCA12/PatternNecessarySafe.lean), observe the β-normal form of the assigned type after i applications of σ followed by j of τ. A link of weight k takes this observation to the same normal form at i−k, j+k, once i and j are sufficiently large. Each composition increases the threshold by a finite amount. Arrow cancellation preserves this property. A descent strictly decreases height, so returning at weight zero is impossible. The first attempt to express this with an auxiliary subterm relation and a nonnegative threshold was left incomplete. The proof uses an integer threshold, one composition rule for binary relations and the height inequality directly.

[At zero](../bridge/TLCA12/PatternAlignedZero.lean) ordinary tree addresses persist. Every strict descent has one nonempty address that works at all sufficiently large powers. The two powers can be shifted in opposite directions only if the resulting repeated-address conditions are consistent. [C324](../research/claims/C324.md) rules out a descent between opposite signs. Normalization higher up need not preserve a repeated address. The example uses precisely this extra freedom.

For [a list](../bridge/TLCA12/PatternCost.lean) with fewer than two arrows total, all strict returns pass through a common arrow vertex if any exist. This gives a way back between any two returns. Opposite signs are then impossible without a zero return. The two pairs of the first check attain the lower bound.

A necessary caution in [#298](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/298) is that a new labelling can abandon every visible arrow here. The present criterion constrains the syntax that must be retained and does not settle the unrestricted commuting versus receiving question. The inductive graph relations range over all integer shifts. A separately verified executable test remains useful.
