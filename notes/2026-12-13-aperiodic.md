# Is a repeatable closed walk necessary?

[Question #280](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/280) · [General reduction](../research/claims/C290.md) · [Concrete counterexample](../research/claims/C291.md)

## What needed testing

For a common pair of substitution words, repeatability on a nonempty closed walk is necessary and sufficient for failure of descent to a fixed positive order. The new sufficient condition in [C289](../research/claims/C289.md) quantifies over every length. Finite graphs force repeated *vertices* in long walks. They need not force the word replacements between visits to be usable twice in succession. Checking one particular circuit never tested this converse.

The example with two opposite slots in [C285](../research/claims/C285.md) does not settle it. Its alternating return is repeatable. In a single stack, a long computation might yield a pumpable segment. With two independent stacks we can move a head across a tape. The moving-tape model matters. Return means the same head-relative configuration, even if an observer at a fixed position would see displacement.

## Repairs

- Keeping the head symbol in one stack first suggested an asymmetric encoding in which a move to the other side could read two symbols. Holding the symbol in the vertex makes both moves replace one letter by one.
- A port guesses the next scanned symbol. Allowing this guess without checking the stack would introduce spurious periods. The giving letter checks it. The slot is attached only to the vertex computed using that same guess.
- Repeating a return can require a different and longer starting word for each repetition. An infinite fixed tape for a closed walk comes instead from the two finite comparable prefixes on each side. One stack may grow while the other shrinks.
- A stationary instruction needs an extra state for the right neighbour. A cycle starting in such a state always visits an ordinary state one step later. The proof rotates the period before contracting it.
- The absence of periodic configurations in SMART is a prior theorem of Cassaigne, Ollinger and Torres-Avilés. We use relative orientations to combine the mirror cases. Bounding a finite run of zeros by the maximum over a finite orbit leaves a gap if the entire side is zero. In that case the machine can put a marker at successively greater finite distances. This contradicts the same bound.

## Limits

The undecidability consequence for **existence** of a successful closed walk uses an external computability theorem. The Lean development checks the reduction and the concrete SMART proof. The reduction generates a hierarchy on both yes and no instances. It cannot by itself prove undecidability of lowering or of unbounded feasible lengths. [#260](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/260) retains the bounded case.
