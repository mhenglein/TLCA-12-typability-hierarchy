# From a prescribed return to an arbitrary walk

[Issue #278](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/278) · [Claim](../research/claims/C289.md) · [Paper](../paper/long-walks.tex)

## Route and repair

The repeated-visit construction in [C286](../research/claims/C286.md) allocates one field per visit. Applied separately to a family of walks, it changes the program as the walk grows. A different typing could then supply larger starting bounds at each length. This does not contradict a bound on any one solution.

Use one term per arity instead. Every slot gets both calls, sharing the same parameter f. Nest the calls under a second parameter k. The outermost third argument still observes f. In the upper typing k discards the first two arguments, so unused results need no common type. For the lower bound, expose f once per visit, then pick any incoming call. At arity zero the chain of calls reduces to k itself, with the outer observation still present. Walks may end there only in the trivial case of a walk with no incoming edge at its last vertex.

An initial estimate using lengths and a largest substitution depth would need a finite alphabet or a restriction on the letters used. Instead charge each letter separately and take the maximum over the finite port words. Compress the tail of a feasible walk and use a least common extension to restart it. This controls the initial weight even when the given run started with a very costly suffix. Each subsequent step adds at most one taking-word charge.

## Tests and scope

The formal proof treats an arbitrary terminal vertex, no distinguished base word, arbitrary repetitions and parallel slots. The last edge supplies the seed, even in the length-one case. Zero quantifier charge and zero word weights require no division. For a common giving and taking word, [the earlier criterion](../research/claims/C288.md) recovers the converse to the implication from repeatability.

A list of ports with a realizable word sequence alone need not follow connected edges. The route and the word sequence in [Long](../bridge/TLCA12/LongPathRoute.lean) use the same list. The test for one circuit does not search over all such lists. [#280](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/280) examines possible strictness. The question of descent for bounded lengths is separate.
