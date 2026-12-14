# Which parameters can keep a comparison from reducing?

[#288](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/288) follows [C300](../research/claims/C300.md) and [C303](../research/claims/C303.md). Fix an arbitrary wiring, including infinite sets and repeated slots, and one finite order i, possibly zero. In a witness for C write σ for the supplier substitution and τ for the receiver substitution. They commute on proper types up to constructor conversion. R sets σ to identity. O uses ordinary shared declarations. New aims concern labellings rather than changes to the original TLCA problem.

## An exact wiring question

Consider the chain of closed schemes D(v,n) obtained by acting n times by τ on the output type at v, then universally closing the whole kind context. The variable judgement D(v,n) ≤ D(v,m) holds for n ≤ m by instantiation. Say the chain stabilizes if some D(v,k) can also be supplied from every later D(v,m). No syntactic fixed point or common stabilization time is assumed.

Choose a set S of vertices. Ask when every labelling having a C solution with stabilizing chains at the vertices of S belongs to O. Try to prove that the exact condition is bounded incoming lengths per vertex after dropping edges **from** S. In the finite case S must meet every directed cycle. For each site choose a time larger than the time of each unmarked supplier and the stabilization index of each marked supplier. Such times exist by finite input lists and induction on remaining height. Declare the scheme at the chosen time. To serve a port at a client time n+1, recover the supplier scheme at n. Instantiate at σ and commute past τ to use the original link. In the other direction refine the two-node counterexample by using a closed identity type off the set of unbounded vertices. All marked outputs then stabilize, while ordinary typing is impossible at any order. Check all quantifiers, including external declarations and unused ports. Look for a lower bound on the complexity of every witness from the strict growth of closed schemes along a backward path.

## Other reductions to test

A common repetition on supplier types under σ should allow a residual receiving substitution using the remaining power of σ with τ. Check whether a one-way use of earlier outputs at later types suffices. On the receiving side, varying periods of input types may suffice by specializing each link further. Finally, separate universally bound parameters from free ones using relative closure. If σ can be absorbed by instantiating the former while τ acts on the latter, try to obtain R directly. This could apply even with both orbits infinite.

Changing only an output by σ and only the inputs of the same judgement by τ is unjustified. A simultaneous substitution acts on the entire judgement. The two-node example that disproves O already belongs to R. None of these conditional attempts by itself resolves whether R and C differ.

## First proof on the branch

[PairSplitBoundary](../bridge/TLCA12/PairSplitBoundary.lean) proves the equivalence and gives a matching two-node example. Universally closed output types only have to stabilize under the full variable judgement. The time chosen at a marked supplier need not be its index of stabilization. Once the client is past that index, any supplier time works. [The constructive retyping](../bridge/TLCA12/PairSplitStable.lean) keeps every term, order and slot and returns closed types. If a particular solution cannot be retyped ordinarily, a [nonempty set of vertices](../bridge/TLCA12/PairSplitPath.lean) with nonstabilizing chains has predecessors within the set.

Next try to quantify how much distinct information every solution must produce. If at one step every supplier can go back from its next closed scheme to the current one, choosing a uniform time gives ordinary sharing. In fact intervals of equal schemes on different vertices may also suffice. Try to characterize the existence of suitable times by propagating lower bounds only at strict changes, and test whether the total number of distinct schemes in a finite wiring must grow linearly with the number of steps. Keep this measure separate from the size of a typing proof.

## Loss at every step

Call n a drop at v when D(v,n+1) cannot supply D(v,n) at the given order. [The interval lemma](../bridge/TLCA12/PairSplitChange.lean) shows that a supplier at time i+1 can reach a requested time h exactly when h exceeds every drop through i. [Start at level zero](../bridge/TLCA12/PairSplitLevels.lean) at every vertex and propagate from a reached level i at u along any edge to v. For each drop j ≤ i at u, reach j+1 at v. The comparison of closed schemes required in the proof has a solution exactly if reached levels are bounded at each vertex. Their maxima give the least choices. This describes one construction with a specified witness. For finite graphs the [height condition](../bridge/TLCA12/PairSplitFinite.lean) for marked vertices says exactly that they meet each cycle.

If there is no ordinary solution, at every step n some supplier must have a drop. Otherwise the constant time n works. Over the first N+1 stages, allow any codes for schemes at a vertex that identify two only if the later supplies the earlier. [The sum of the sizes](../bridge/TLCA12/PairSplitCount.lean) of these lists of codes on d vertices must be at least d+N. Charge step n<N to the code at some dropping supplier at n. That code cannot recur there later. The d final codes are still available. This counts entries separately at each site. It gives no lower bound on the size of an arbitrary proof or an algorithm with symbolic sharing.

[One self-loop](../bridge/TLCA12/PairSplitLimit.lean) attains N+1 entries. Choose output X → X, input X and receiving substitution X ↦ X → X. The delay returning its input under one binder cannot be typed ordinarily. With the same declarations and action the identity can, even though the same construction fails at every choice of times. Thus the types and substitutions alone cannot decide ordinary retypability of an individual term. Next test the analogous losses on the supplier side against reduction from C to R.

## Matching a common step on the supplier side

Use open types here, with the original kind parameters fixed. Write x:P ⊢ x:Q for the full variable judgement at the given order. For an integer d>0, ask at a port whether, at some time n,

    x : A(src e) σ^(n+1) ⊢ x : B(e) τ σ^(n+d).

The same d must work for all ports. Each success continues at all later n by substitution. With finitely many ports take a common n. Act on every local judgement by σ^(n+1) and retain only the receiving substitution σ^(d−1) followed by τ. This should give R by commutation. Without R, each positive d should therefore have a port failing at every n.

Try a stronger consequence. A type T between A(src e)σ and B(e)τ in the variable judgement can advance by d whenever an earlier open iterate under σ supplies a later one d steps away. Shift this comparison forward and iterate it. Any positive multiple works. With finitely many ports take the product of the local positive advances. Thus failure of R should require a port where *every* intermediate type has no forward comparison at *any* distance, including both endpoints. Check the case of finite vertex set and infinite ports using the output types alone. Do not assume the reverse direction of a comparison fails or that these conditions suffice to distinguish C from R.

## Checked on the research branch

[One positive advance shared by all links](../bridge/TLCA12/PairSplitSkip.lean) suffices at every order. If the vertices or the ports are finite, failure of R requires a port failing at every time for each proposed advance. The port may depend on the advance. The [finite reduction](../bridge/TLCA12/PairSplitPorts.lean) keeps every used port and one representative per supplier when needed, so unused ports still have assignments.

[Finite lists of intermediate types](../bridge/TLCA12/PairSplitBetween.lean) suffice on arbitrary networks if each admits a forward step. With finite vertices or finite ports, [R is exactly C with a witness](../bridge/TLCA12/PairSplitEnds.lean) where each link has some intermediate type with a forward step. The reverse construction has content for a given C witness. The easy direction uses the identity supplier action. If R fails, every C witness has a single port with no such intermediate. Neither original endpoint can have a forward step under σ there. This is a necessary condition for separation. Existence of a witness with no advancing intermediate does not rule out another witness.

[The two-node lower bound](../bridge/TLCA12/PairSplitMinimum.lean) also holds in the marked setting. The next question is whether one can always obtain a witness with advancing intermediates, perhaps by closing only some parameters. The open and closed comparisons are very different. For an open type X under X ↦ X → X there is no automatic instantiation of its free parameter.
