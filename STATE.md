# Current research state

**The general collapse question remains open.** A term can now create a shared declaration under live assumptions and consume a higher-order output that has no convertible F₁ type. The target retypes that output. Lean also proves why β-equivalent observations sometimes have to share a target variable. A sound procedure recovers individual annotations. The remaining problem in #4 is to make those annotations agree at every rule of a raw source derivation. [Closed example](research/claims/C013.md) · [Necessary sharing](research/claims/C014.md) · [Recovery and its boundary](research/claims/C015.md) · [Q021](research/questions/Q021.md)

**The full numeral family fits F₁.** For every pair of naturals, the raw term `(Nₘ Nₙ) K` has a first-order typing. The proof uses unary type constructors and preserves the result type from #5. The general implication for arbitrary Fω-typable terms remains open. [Ordinary proof](research/claims/C001.md) · [Lean proof](formal/FrontierResearch/Problem5/F1/Q010.lean) · [Independent checks](reviews/2026-12-08-first-order.md)

## What is checked

| Result | Evidence |
|---|---|
| The kind grammar admits exactly kinds of numerical order at most one. Constructor conversion preserves the kind of both endpoints and every intermediate expression. | [Rules](formal/FrontierResearch/Problem5/F1.lean) · [Order and substitution](formal/FrontierResearch/Problem5/F1/Boundary.lean) |
| Every restricted typing gives an Fω typing of the same term, in the same context, at the same type. | [Embedding](formal/FrontierResearch/Problem5/F1/Embedding.lean) |
| The general numeral proof uses one unary constructor at a time. Its result contains exactly `n^m` extra arrows with a fixed domain. | [Theorem and inductions](formal/FrontierResearch/Problem5/F1/Q010.lean) · [Boundary cases](formal/FrontierResearch/Problem5/F1/Boundary.lean) |
| Finite variables indexed by normal form preserve and reflect rigid applications; a first-order body respects that choice after substitution. | [Canonical slots](research/claims/C003.md) · [Conversion](research/claims/C004.md) |
| A shaped derivation can erase one free H throughout. A single-observation scheme can be passed, returned and used under an outer unary type binder. | [Fixed H](research/claims/C005.md) · [First-class schemes](research/claims/C010.md) |
| A finite annotated subject can be typed in Fω with one outer high universal and in F₁ with ordinary universals. | [Finite introduction](research/claims/C007.md) |
| New quantified schemes may be introduced below live assumptions, with different binder widths and nested scopes. A returned scheme can be instantiated even when its observed output itself needs retyping. | [General rule](research/claims/C012.md) · [Interacting term](research/claims/C013.md) |
| Independent observations can ask for an uninhabited type. Convertible source types return identical codes in the same observation context. | [F₁ model](research/claims/C014.md) · [Source type checker](research/claims/C015.md) |
| The earliest rank-one example we located is Urzyczyn's 1991 report about 22K. The 1993 lowering result has an occurrence restriction. The editors flag the 1997 collapse argument as incorrect. | [Literature guide](sources/literature.md) · [Search scope](sources/search-log.md) |

## Where to contribute

| Issue | Independent next question |
|---|---|
| [#4 · Specialization](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/4) | How far do the fixed-head and shared-declaration theorems extend? [Exact checked cases](research/questions/Q004.md) |
| [#21 · Recovering a whole derivation](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/21) | Two local shortcuts now have checked counterexamples and repairs. Can a source condition give compatible choices throughout a full derivation? [Examples](research/claims/C016.md) |
| [#5 · Separation](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/5) | Can shared uses of one declaration force order two under *every* choice of typing? The numeral family provides a control. |
| [#6 · Prior proof](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/6) | Which step in Małecki's 1997 argument fails? The editorial warning gives no lemma or counterexample. |
| [#7 · General conjecture](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/7) | Can every Fω-typable pure term be typed in F₁? |
| [#8 · Partial lowering](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/8) | Find the theorem pages for the 1992 manuscript or the 1993 publication. Two print holdings are verified. [Source audit](sources/ghr93.md) |
| [#9 · Presentation comparison](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/9) | Which direction relates Girard's saturated connective syntax and the curried formal syntax? Prove the direction a general result needs. |

See the [contribution guide](CONTRIBUTING.md) before claiming an issue and the [research index](research/INDEX.md) for the record behind it.
