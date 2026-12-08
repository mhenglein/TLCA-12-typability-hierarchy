# Current research state

**The full numeral family fits F₁.** For every pair of naturals, the raw term `(Nₘ Nₙ) K` has a first-order typing. The proof uses unary type constructors and preserves the result type from #5. The general implication for arbitrary Fω-typable terms remains open. [Ordinary proof](research/claims/C001.md) · [Lean proof](formal/FrontierResearch/Problem5/F1/Q010.lean) · [Independent checks](reviews/2026-12-08-first-order.md)

## What is checked

| Result | Evidence |
|---|---|
| The kind grammar admits exactly kinds of numerical order at most one. Constructor conversion preserves the kind of both endpoints and every intermediate expression. | [Rules](formal/FrontierResearch/Problem5/F1.lean) · [Order and substitution](formal/FrontierResearch/Problem5/F1/Boundary.lean) |
| Every restricted typing gives an Fω typing of the same term, in the same context, at the same type. | [Embedding](formal/FrontierResearch/Problem5/F1/Embedding.lean) |
| The general numeral proof uses one unary constructor at a time. Its result contains exactly `n^m` extra arrows with a fixed domain. | [Theorem and inductions](formal/FrontierResearch/Problem5/F1/Q010.lean) · [Boundary cases](formal/FrontierResearch/Problem5/F1/Boundary.lean) |
| The earliest rank-one example we located is Urzyczyn's 1991 report about 22K. The 1993 lowering result has an occurrence restriction. The editors flag the 1997 collapse argument as incorrect. | [Literature guide](sources/literature.md) · [Search scope](sources/search-log.md) |

## Where to contribute

| Issue | Independent next question |
|---|---|
| [#4 · Specialization](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/4) | Does replacing one higher-order constructor at finitely many closed arguments preserve typing after substitution? |
| [#5 · Separation](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/5) | Can shared uses of one declaration force order two under *every* choice of typing? The numeral family provides a control. |
| [#6 · Prior proof](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/6) | Which step in Małecki's 1997 argument fails? The editorial warning gives no lemma or counterexample. |
| [#7 · General conjecture](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/7) | Can every Fω-typable pure term be typed in F₁? |
| [#8 · Partial lowering](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/8) | What were the exact occurrence restrictions in the 1993 result? Compare them with #4. |
| [#9 · Presentation comparison](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/9) | Which direction relates Girard's saturated connective syntax and the curried formal syntax? Prove the direction a general result needs. |

The formal and literature contributions are integrated. No work paths are currently claimed. See the [contribution guide](CONTRIBUTING.md) before claiming an issue and the [research index](research/INDEX.md) for the record behind it.
