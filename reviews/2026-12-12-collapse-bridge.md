# Independent checks of the TLCA #12 comparison

12 December 2026 · [Mathematical claim](../research/claims/C258.md) · [Run the checks](../bridge/README.md)

## Whose proof and which version?

Xuyang Peng's [Theorem 1.1](https://hexagonmath.org/pdf/2612.01358v1#page=1) supplies the mathematical collapse. We used the [unmodified Lean source](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) at `2225cccf2680b0c17fd527a4fefc0938a7318b00`. Our contribution is the Lean comparison with the original project and its consequences. We do not claim priority for collapse. The [PDF checksum](../sources/checksums.md) identifies the manuscript used for the ordinary reading.

## Scope review

A fresh reviewer compared the [original TLCA question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) with [41fc1b3](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/41fc1b317164863865158be4e3ee817e28094991/bridge) independently of the build. The reviewer found no extra premise, missing typing rule or subject change in either direction. We checked the later additions separately. The original comparison files are identical at [5f3c3bc](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/5f3c3bc2293ba4afbdfb77046f4f072eefd74459/bridge) except that the variable lookup lemma is now accessible to the new translation.

| Possible gap | Check |
| --- | --- |
| Only closed or normal terms | `collapse` takes any raw term m and a proof of `Omega.Typable m`. No normality, finite observation, closure, height or linearity premise occurs. |
| New result for a reduct | `read_encode` is structural equality, valid even on untypable terms. No reduction of m occurs. |
| Additional source restriction | `representCtx` uses exactly the input's proper-assumption premise. `encodeTyping` preserves all six rules. The confluence argument handles transitivity through ill-kinded expressions. |
| A weaker F₁ | `lowerRanked` bounds domains, universal binders and instantiations. Conversion reflection checks intermediate kinds. `lower` checks every output declaration and chooses a ground ambient context. |
| Same name for a different theorem | `TLCA12.Consequences.original` inhabits the earlier `LiveCollapse.Collapse` definition. `typable_iff` uses the original embedding for the converse. |
| Saturated constructors | [C259](../research/claims/C259.md) gives conversions for the result and each term slot. Its control instantiates at a partially applied binary variable. Equality of decorated proof terms is outside the claim. |

The [controls](../bridge/TLCA12/Controls.lean) build actual inputs. They read index 1 with an unused index 0, type λx.x x by polymorphic self-instantiation, test a β detour through a provably out-of-scope variable, and use H X while another argument is still missing. The [consequences](../bridge/TLCA12/Consequences.lean) also feed in the two-projection example of Q004.

## Kernel replay

On arm64 macOS with Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), the following checks passed. Each row counts declarations in the exported dependency closure, including Lean dependencies. Rows overlap.

| Source | Named roots | Lean kernel | Nanoda |
| --- | ---: | --- | --- |
| Pinned external project | 4,100 including all 31 requested goals | PASS | 15,759 checked, zero errors |
| Fresh clone at `5f3c3bc2293ba4afbdfb77046f4f072eefd74459`, `python3 bridge/check.py` | 19 | PASS | 3,928 checked, zero errors |
| Same clone, `python3 bridge/check.py --consequences` | 25 | PASS | 4,670 checked, zero errors |

The external replay ran the steps in [verify.sh](https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/verify.sh), using Python to pass the list of roots in place of Bash 4’s `mapfile`. The comparison uses a different export rooted in our theorems. It passes the same file to Lean and Nanoda and permits only `propext`, `Classical.choice` and `Quot.sound`. The main theorem depends on all three. No custom axioms or unfinished proofs are needed.

The core builds with warnings as errors. The optional replay emitted deprecations from earlier 4.33.1 imports under 4.36.0. It independently checked the new corollaries with warnings as errors. The [original formal audit](../formal/README.md) is separate from both commands.

## Consequences and limits

- C002 still proves the converse. C004 supplies reflection for the target. C242, C246 and C250 now give actual results by applying the forward directions of their equivalences. In particular [Q224](../research/questions/Q224.md) has both judgments with empty contexts.
- [Q045](../research/questions/Q045.md) used Q007 as a research target. The established reduction remains valid. The implication now holds unconditionally. [Q005](../research/questions/Q005.md) and [Q178](../research/questions/Q178.md) have no witness.
- We did not replace the hypotheses of C007 or C074 with an unconditional finite-table construction. Q004's prescribed transformation, Q008's historical condition and preservation of any prescribed type remain separate. In particular, the [1993 announcement](../sources/ghr93.md) is not a dependency of collapse.
