# What remains after TLCA #12

This is the disposition of the 30 issues open at [184d56d](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/184d56d9d69ff3920489bf3194c8e80e34498543), before the two release tasks. There are five positive answers, one impossible premise and 24 questions with work left. None is an obstacle to the [main theorem](claims/C258.md).

The distinction is the order of the choices. We may pick a new typing of the whole program, then extract compatible uses in that typing. We cannot first fix arbitrary types for the uses and insist they survive. [C261](claims/C261.md) covers shared requests. [C271](claims/C271.md) adds literal atomic sequents and one use of the projection. [C260](claims/C260.md) shows why even equal endpoints can fail to survive.

## Settled in Lean (5)

| Issue | Record | Disposition |
| --- | --- | --- |
| [#52](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/52) | [Q052](questions/Q052.md) | [C271](claims/C271.md) preserves W → W for one use under the stated normality and non-erasure assumptions. |
| [#56](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/56) | [Q056](questions/Q056.md) | [C271](claims/C271.md) keeps the atomic result and context even for arbitrary terms. |
| [#121](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/121) | [Q121](questions/Q121.md) | The whole call yields marked requests that share a closed declaration of I or K. |
| [#132](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/132) | [Q132](questions/Q132.md) | The same argument selects exactly two bare requests and certifies agreement. |
| [#162](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/162) | [Q162](questions/Q162.md) | One inner prefix works for every request of the open probe N. |

## Superseded by collapse (1)

| Issue | Record | Disposition |
| --- | --- | --- |
| [#116](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/116) | [Q116](questions/Q116.md) | No critical counterexample exists. This supplies no binary factorization construction. |

## Historical questions (2)

| Issue | Record | Disposition |
| --- | --- | --- |
| [#6](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/6) | [Q006](questions/Q006.md) | Peng’s Appendix A identifies Proposition 43 and Corollary 44. Direct comparison with the 1997 chapter remains. |
| [#8](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/8) | [Q008](questions/Q008.md) | The precise 1993 restriction remains unverified. Retrieval is deferred. |

## Partly answered (4)

| Issue | Record | Disposition |
| --- | --- | --- |
| [#4](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/4) | [Q004](questions/Q004.md) | The same term has an F₁ typing. A prescribed finite substitution table is a separate demand. |
| [#48](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/48) | [Q048](questions/Q048.md) | An Fω premise suffices for typability. The requested non-erasing wrapper and its reverse implication need a construction. |
| [#232](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/232) | [Q232](questions/Q232.md) | The application can be typed. The single-use case is settled. Preserving W → W under repeated three-argument calls remains open. |
| [#235](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/235) | [Q235](questions/Q235.md) | The application can be typed. The proposed canonical guard and exact operator equivalence still need proof. |

For #235 use the notation of [Q235](questions/Q235.md). At r of type W, instantiate r at J → W and U to give r p I type J → W. Give r I type J by instantiating r at U and a fresh A, then generalizing A. Thus q has type W → W in Fω and q K has type W there. [C258](claims/C258.md) supplies some F₁ typing for q K. This observation about the whole application leaves the exact canonical question open.

## Separate research questions (18)

| Issue | Record | Disposition |
| --- | --- | --- |
| [#21](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/21) | [Q021](questions/Q021.md) | Derive compatible annotations at every source rule. |
| [#24](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/24) | [Q024](questions/Q024.md) | Track higher-order declarations through ordinary substitution. |
| [#25](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/25) | [Q025](questions/Q025.md) | Align observations of different higher-order binders. |
| [#26](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/26) | [Q026](questions/Q026.md) | Align several observations of one binder under application and introduction. |
| [#30](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/30) | [Q030](questions/Q030.md) | Synthesize a producer when selecting an instance of a variable-headed operator. |
| [#34](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/34) | [Q034](questions/Q034.md) | Find a declaration that serves both a function body and all specified callers. |
| [#87](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/87) | [Q087](questions/Q087.md) | Use one declaration across all exact caller families, chosen before seeing the callers. |
| [#89](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/89) | [Q089](questions/Q089.md) | Preserve dependencies among calls to f x. |
| [#93](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/93) | [Q093](questions/Q093.md) | Match independently quantified templates. |
| [#134](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/134) | [Q134](questions/Q134.md) | Relate Pistone’s constraints to the chosen translation. |
| [#166](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/166) | [Q166](questions/Q166.md) | Test whether two inner binders can do more than one on closed lambda inputs. |
| [#186](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/186) | [Q186](questions/Q186.md) | Use three rounds of reduction without an Fω typing of the original term. |
| [#203](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/203) | [Q203](questions/Q203.md) | Keep the prescribed type D(w) derived from the endpoint. |
| [#212](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/212) | [Q212](questions/Q212.md) | Infer typability from an exact three-round path without an Fω premise. |
| [#225](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/225) | [Q225](questions/Q225.md) | Share one declaration across both copies of a without assuming an Fω typing. |
| [#239](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/239) | [Q239](questions/Q239.md) | Type the entire test given only separate typings of its extra arguments. |
| [#241](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/241) | [Q241](questions/Q241.md) | Align leading quantifier kinds beyond the existing padding result. |
| [#242](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/242) | [Q242](questions/Q242.md) | Construct one selector for every aligned call, including self-application. |

The [research index](INDEX.md) is the current ledger. Older notes, reviews and closed-issue descriptions record the search at the time. [The archive](../HISTORY.md) preserves that context.
