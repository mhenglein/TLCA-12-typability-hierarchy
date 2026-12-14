# Can a program test a common final word?

[Issue 293](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/293) follows [walk tests](2026-12-14-walk-test.md). Fix two nonempty histories p and q in reverse order. Incidence and the names of the ports are fixed. The histories have a common target if at least one vertex admits both. Repetitions and overlapping suffixes are allowed. Aim for literal success at every order iff there is no common final word at a common vertex, and failure even with all variable rules otherwise.

## Positive route to test

Use forward copies of every port and reversed copies of the ports in p. In the auxiliary language computation the unused reverse copies of other ports take the empty word. The receiving range therefore stays finite when that of the original wiring is finite. For each tail h of p, take the language reached by running q and then undoing the part of p before h, reversing the corresponding prefix of the stored list. Its type is denoted by Z(h). If the two languages are disjoint, Z([]) is I. At the other end Z(p) is exactly the type assigned to q. Between these two extremes, the reversed derivative identity is the required input equation. At unrelated ports use ordinary forward extensions to supply preimages. No relation between the free substitutions of different diagrams is assumed.

At every vertex return a triple with a left and a right history row and an application check. The left coordinates have type Z(h) → I and the right ones have the ordinary forward language types. Δ works at both initial coordinates when the two end languages are disjoint. Each active nonempty entry is a neutral projection from a supplier. Use a constant identity function for inactive left entries. At a common vertex apply the two final entries. Elsewhere put identity. If there is no common vertex at all, use a constant identity labelling instead. Only the wiring decides which program to use.

## Negative route and test for completeness

For a feasible common word t, build one instance of each vertex at t revealing every active entry of length at most n ending at t. Induct on n. For each last port e whose receiving word divides t, choose the same residual for all uses. Trace cancellation and the derivative equation propagate every possible history, even when the two choices share a suffix. At the common vertex inversion of the third field must now type Δ Δ. Avoid assuming product types.

Then test whether pairwise intersection of principal trace ideals forces every finite intersection. On infinite networks with bounded incoming lengths at each vertex, only finitely many histories enter each vertex. A pair test could extend the finite ordinary-sharing characterization to these networks under finite receiving range. Growth with no finite conflict and general order descent with comparisons retained remain separate problems.

## Test proved on the research branch

The first list may be required nonempty, the second may be empty. [The criterion](../bridge/TLCA12/CrossTestCriterion.lean) assumes routes to a common target. If no common vertex exists, there is no reason to test the words. This avoids a separate branch in the syntax. All ten proof modules pass strict serial compilation. [Simultaneous cuts](../bridge/TLCA12/CrossTestCut.lean) realize both observations by induction on the available depth. They do not choose two inconsistent arguments at a shared slot. Classical choice provides predecessor instances, with an independent bottom variable for inputs at which no continuation exists.

For the next step use the existing finite prefix join theorem, together with finite receiving range. A nonempty final language has a generator whose letters all come from receiving words. Thus if every incoming history admits a final word of length at most N(v), only finitely many final languages occur there. Pairwise intersection should suffice to give a common endpoint. This condition is weaker than a bound on lengths of incoming walks. A loop x → x already has a bounded final word for arbitrarily many steps.
