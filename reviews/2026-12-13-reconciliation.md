# Branch, issue and paper review · 13 December 2026

Baseline [e7a7cec](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/e7a7cec92b113bcddd03526ebb47aecf8f8693a0) included [PR 256](https://github.com/mhenglein/TLCA-12-typability-hierarchy/pull/256). No other PR existed at the opening inventory. [Issue 258](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/258) records the integration and final public checks. The [branch inventory](2026-12-13-branches.tsv) freezes the opening tips, including local-only branches. Ongoing work advanced the paths and cutoff tips during the audit.

## Method and outcome

Compare each branch with the baseline using `git merge-base --is-ancestor TIP BASE`. For divergent histories, compare each path changed from the merge base to the tip with the current tree and all objects reachable from BASE. A matching historical blob certifies preservation in history only. Read the remaining patches for distinct statements, examples and limits. The inventory records the first applicable column below.

| Scope | Ancestor | Same changed files | Also historical versions | Further review | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Public, including main | 91 | 4 | 17 | 11 | 123 |
| Local, including matching public tips | 93 | 6 | 24 | 22 | 145 |

Only 89 inactive public heads were retired in this pass. All were ancestors, unprotected, with clean matching local checkouts. The deletion used an atomic push after a dry run with a check of the server's exact old object IDs. All 34 other heads had the same tips immediately before and after the push. Preserve `codex/p12-generic` for the older source URL in [#34](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/34). No local branch or worktree was removed. Three missing detached worktree paths had no contents available for inspection.

## Distinct versions and failure cases

An independent reader compared the divergent batch, nesting, reader and binary work. The following differences explain why copying the older files wholesale would lose information.

* **Mixed and batch clients.** [The concrete mixed client](2026-12-12-batch.lean) remains available, with the generic endpoints in [BatchInput](../formal/FrontierResearch/Lowering/BatchInput.lean). [RoundPair](../formal/FrontierResearch/Lowering/RoundPair.lean) and [BatchAdvance](../formal/FrontierResearch/Lowering/BatchAdvance.lean) cover the identity, replay and transfer arguments. [The unfinished-input test](2026-12-12-batch-full.lean) still probes the boundary.
* **Nesting and passivity.** The [index](2026-12-12-nest-index.lean) and [powers](2026-12-12-nest-powers.lean) clients and [dropped-hypothesis tests](2026-12-12-nest-depth.lean) survive. [NestSufficient](../formal/FrontierResearch/Lowering/NestSufficient.lean) checks the occurrence and non-variable conditions. The old mixed-family wrappers follow from MixPassive.direct and NestSpec.iterate.
* **Finite readers.** The [multi-column reader](../formal/FrontierResearch/Lowering/FiniteReadMulti.lean) accepts some distinct columns that the older parser rejected. Reinstating that rejection as a general obstruction would be wrong. Open inputs still fail the scope test. The untracked reader-table variation explores a row permutation by Church selectors. It has no separate verified claim. See [C050](../research/claims/C050.md), FlagReader, TreeStates and [AlgebraTyping](../formal/FrontierResearch/Lowering/AlgebraTyping.lean) for the established constructions.
* **Binary translation.** ProperInputs.valid and the current compilation lemmas replace private substitution helpers. The eligibility proof uses eligible_kind_eq_star. The dirty BinaryCross scratch file already matched the integrated content. The local positive-head, sweep, scope, support and fixed or flat self-call variants reorganize auxiliary proofs. No additional separation or universal claim was identified.
* **Current work.** [The tower note](../notes/2026-12-13-towers.md) records the earlier proof and [C265](../research/claims/C265.md) gives the stronger bound. Paths and schemes are integrated together in [the reviewed proof](2026-12-13-paths.md). The small and minbound branches feed the active [cutoff investigation](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/250). Shorter examples alone do not prove minimality. No such claim is included in this integration.

## Issues and publications

Of the 34 issues at the opening inventory, [C262](../research/claims/C262.md) and [C264](../research/claims/C264.md) settled #248 and #254. [C271](../research/claims/C271.md) settles #52 and #56. [C270](../research/claims/C270.md) answers #255. The [24 older questions](../research/closeout.md) and #249–253 retain independent work. In particular, intermediate target orders for normalized height, exact unpadded arrows and repeated uses of the projection still need proofs.

All seven current [papers](../paper/README.md) have editable LaTeX and a PDF built from it. The [original PDF](../output/pdf/why-higher-order-types-can-disappear.pdf) keeps its public path. There was no remaining duplicate Markdown paper to retire. Historical proof reviews, research records and supporting notes retain their separate purpose. A clean cached `python3 paper/build.py --check` reproduced all seven PDFs at [the audited commit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/7d6032bf296da8de20a2ae0d82e69240ad3a2177).
