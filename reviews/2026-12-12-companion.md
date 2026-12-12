# Independent review of the four-page companion and local separation

12 December 2026 · [Q246](../research/questions/Q246.md) · [Q247](../research/questions/Q247.md)

The independent reader examined the [TLCA statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html) and four rendered pages before reading the Lean files. Their first reading identified the following tests.

- Can the contexts and result change while each free-variable position and application stay fixed?
- In what order are H and X selected? Is there only one declaration of e?
- What conditions on v make the final-identity equivalence true?
- Is the negative result about *all* equal-endpoint types in F₁?

## Findings

The reader found no mathematical or notation errors. They confirmed the scope of the main implication, both examples, and the first separation. The formal collapse and separation arguments are [Peng’s](../sources/peng26.md). Our work connects them to the repository judgments. The following is the integrator’s summary of the checks.

| Claim | Check |
| --- | --- |
| Same term | [lower](../bridge/TLCA12.lean) preserves the subject and length of its term context. [encodeTyping](../bridge/TLCA12/Source.lean) covers all six typing rules. [read_encode](../bridge/TLCA12/Basic.lean) restores every index. The reverse is by inclusion. |
| Projections | [projections](../bridge/TLCA12/Paper.lean) uses a single binary variable and the same two free ground variables. The conclusion about one free name belongs to the general theorem. |
| Shared client | [calls and whole_program](../formal/FrontierResearch/Lowering/FiniteMixedClients.lean) use the fixed order-two choice and distinct non-convertible requests. [client](../bridge/TLCA12/Paper.lean) checks the printed F₁ scheme and both lookups at the same index. |
| Final identity | [Test and collapse_iff](../formal/FrontierResearch/Lowering/LiveLast.lean) require closedness, normality, one use of each of three binders and the two designated typings. [repaired and finalIdentity](../bridge/TLCA12/Last.lean) check one concrete member, with the uninhabited domain excluded by [no_closed_bottom](../formal/FrontierResearch/Lowering/Inhabitation.lean). |
| Equal endpoints | [Boundary](../bridge/TLCA12/Boundary.lean) checks definitional equality with the index-one witness, existence in Fω, ordinary closed typability in F₁ and exclusion of every F₁ endomorphism type, including free constructor variables. Identity is a genuine positive control. |

The reader ran `lake env lean -DwarningAsError=true` on `TLCA12.lean`, `TLCA12/Paper.lean` and `TLCA12/Last.lean` in [the reviewed tree](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/a4590815263b1a275081dc4154eb036eabe25b4a/bridge). PASS. Key axiom reports were within the three permitted axioms. The integrator separately replayed the [three checker modes](../notes/2026-12-12-closeout.md).

## Final reading and link checks

The first draft left implicit why replacing the inner I with p preserves the hypotheses. Page 3 now states both reasons. The assumption gives p type D in Fω, and closed normality supplies some F₁ type. The [witness proof](../formal/FrontierResearch/Lowering/LiveLast.lean) uses precisely these facts. The two judgments need not use the same type for p.

All four pages were rendered and inspected. The integrator matched the 23 repository links to [00bd394](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/00bd39483dcdba6522c4307a14220b9e670f825d) and the four upstream links to [2225ccc](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) with Git. The other five links point to the question and Peng’s paper. [Rebuild instructions](../paper/README.md)

## Remaining-issue review

An independent check of [Requests](../bridge/TLCA12/Requests.lean) confirmed the quantifiers and the inhabited control for [C261](../research/claims/C261.md). The recorded witness is an actual marked derivation. [Reads.reduct](../formal/FrontierResearch/Lowering/CriticalDemands.lean) forgets the marks. The agreement for N permits the empty list. Its uniform context must have enough slots, including at least one for the free receiver. The claim concerns the open probe in [Q162](../research/questions/Q162.md). No result about an arbitrary fixed reduct typing follows.
