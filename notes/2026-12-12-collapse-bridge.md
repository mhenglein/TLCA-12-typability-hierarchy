# Comparing the two formalizations, 12 December 2026

Plan for [#243](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/243), at `8df1adad`. The [external proof](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) is a new, independent route. It does not supply the 1993 occurrence condition.

1. Replay the external project unmodified at its pinned Lean version. Check what its collapse theorem actually assumes.
2. In #244, translate every well-formed Fω input, preserving every term node and index, including free indices. Erase intrinsic kinding to raw syntax. Show erasure commutes with weakening and substitution and is injective at a fixed context. Join raw conversions using confluence, then lift each reduction starting from the well-kinded ends. A direct induction on raw conversion would assume unjustified kinding at transitivity.
3. In #245, use order-one derivations over a singleton ground context. Translate the constructor bound to first-order kinding. Reflect conversion between the two well-formed first-order ends. Check even declarations never read by the proof.
4. Compose in Lean. Return exactly the input term, permitting a change in declarations and result type. Check context length, open and closed subjects, the converse, and both kernels on the combined proof. If any comparison fails, identify the offending rule before drawing a conclusion.
