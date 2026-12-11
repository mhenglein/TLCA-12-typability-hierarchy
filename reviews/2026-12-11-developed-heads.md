# Review of parallel reduction and bottom typing

The result concerns a term with an existing F₁ derivation. The reduction relation itself has no typing premise. Its four rules match the parallel reduction in the Confluence chapter of *Programming Language Foundations in Agda*. A source redex can develop both children and then substitute. An application whose operator becomes a lambda during the round must wait to contract that application. [Reference rules](https://plfa.github.io/Confluence/) · [TLCA #12 statement](../research/problem.md)

The positive client gives the unreduced duplicating program a concrete F₁ type before invoking the theorem. Its argument computes free index 1. An ordinary step in either child, or at the root, leaves the head hidden. The negative client exhibits an F₁-typable term which does reach a free head but misses in one parallel round. A third client gives the selected variable a type from which it can obtain ∀X.X by instantiation. The other free declaration is rigid. [Constructor-level tests](2026-12-11-parallel-head.lean)

Replay each Lean client from `formal` with `lake env lean ../reviews/<filename>` after `lake build`. The issue records the integrated commit, clean kernel replay and review results. [Issue 145](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/145)
