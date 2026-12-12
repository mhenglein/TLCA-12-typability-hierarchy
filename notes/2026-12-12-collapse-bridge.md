# Comparing the two formalizations, 12 December 2026

Plan for [#243](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/243), at `8df1adad`. The [external proof](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) is a new, independent route. It does not supply the 1993 occurrence condition.

1. Replay the external project unmodified at its pinned Lean version. Check what its collapse theorem actually assumes.
2. In #244, translate every well-formed Fω input, preserving every term node and index, including free indices. Erase intrinsic kinding to raw syntax. Show erasure commutes with weakening and substitution and is injective at a fixed context. Join raw conversions using confluence, then lift each reduction starting from the well-kinded ends. A direct induction on raw conversion would assume unjustified kinding at transitivity.
3. In #245, use order-one derivations over a singleton ground context. Translate the constructor bound to first-order kinding. Reflect conversion between the two well-formed first-order ends. Check even declarations never read by the proof.
4. Compose in Lean. Return exactly the input term, permitting a change in declarations and result type. Check context length, open and closed subjects, the converse, and both kernels on the combined proof. If any comparison fails, identify the offending rule before drawing a conclusion.

## Outcome

[The combined theorem](../research/claims/C258.md) and [the saturated comparison](../research/claims/C259.md) passed. The full external proof needed its own 4.36.0 toolchain. An initial 4.33.1 trial hit unavailable library lemmas. A separate Lake package keeps the original definitions unmodified and selects only their required modules.

A second route checks [Q009](../research/questions/Q009.md) independently of general retyping. It lifts the original F₁ proof at order one, gives each free connective its original index, and uses the external normalization theorem. Re-reading the normal assumptions and result gives conversions inside F₁. A partial application and an unused slot exercise the boundary. [Evidence and limits](../reviews/2026-12-12-collapse-bridge.md).
