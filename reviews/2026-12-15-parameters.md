# Independent review and replay for #304

15 December 2026 · [issue](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304) · [working record](../notes/2026-12-14-parameters.md) · base [6c6be16](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6c6be160f5bba9e4928bae7c390a47a7c82f6348).

This review covers C338–C354. The target is one variable with shared type patterns or a list of equations with common commuting actions. Xuyang Peng proved the original collapse and endomorphism separation. The comparison with his quantitative height separation, uniform semi-unification and grammar compression is in the papers. No priority claim for an existing doubling construction or an unrestricted retyping result is intended.

## Manuscript-first readings

Five independent AI readers worked separately. Each was asked to read the assigned manuscript before the formal sources and challenge it on its own terms. The readers had read-only scopes. Their reports are independent of the computational checks. These were internal reviews, without external peer review.

### Free parameters · C338–C340

The reader began with [64fe826](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/64fe826b0f3499a9097ec62cfe2f1ff036f9d6a1), checked the n = 1 data and total bounds (105 and 605) and the n = 2 cycle, then read the Lean counterparts. The general two-action packing proof encoded identity as a table. This did not by itself justify keeping the right action literally fixed. The binary counter already used identity. [Fixed.pack](../bridge/TLCA12/ParameterFixed.lean#L49) now translates just the left action, with a [separate exact theorem](../bridge/TLCA12/ParameterFixed.lean#L78).

The reader also asked for an explicit count of different subtrees, the persistence step in the observation proof, and unambiguous source revisions. [Witness.distinct_input](../bridge/TLCA12/ParameterWitness.lean#L11) now injects all indices into subtrees of the unshifted normal input for identity t. The article separates this case from the extra right steps needed for arbitrary t. Recheck at [62852f0](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/62852f0975c1745b152bb6d0469d399c890d2143) passed. The later size paper improves the polynomial and gives a stronger fixed-side lower bound.

### Restricted arity · C341–C344

The reader began with [d147036](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/d147036041c4b3168f682f3b0d029a63edfae23b). The first reading identified the one-entry restriction, internal orders, β-only expansion and four-entry encoding as the main risks. The subsequent comparison with the formal results found no counterexample. The numerical example uses c(B) = 16, c(U₂) = 2^4096, giving depth at most 4095. The depth-three fixed witness has precisely the admissible kind U₂.

[The revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/c193703a7ea3cd152a4a6777df803b4980a72337) made the quantification over K = [I] explicit and added the first-order obstruction and witness. The reader queried a possible need for internal order restrictions in the obstruction. The wrapper for ranked equations carries such bounds. The underlying [unit gain theorem](../bridge/TLCA12/ParameterCount.lean#L58) requires only a first-order free context, commutation and the observed gain. The reader confirmed that resolution at [12520b5](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/12520b551ca334f3edde76f2c1ecfd1f30f8943d). [The final exposition](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/2f0a490ad3d41dfdcc11d391df4baf928e74159e) expands the normal-form argument under arbitrarily kinded binders and links the [classification](../bridge/TLCA12/ParameterCapacity.lean#L64). Neither exact higher thresholds nor their equality is asserted.

### Written size · C345–C346

The first reading of [6fb38bb](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6fb38bbac16d79ffe4130540754add6240683e8a) withheld a verdict pending checks of internal order, certificate scope and the two-action asymptotic claim. After comparing all 19 new modules, the reader found no mathematical counterexample or cost arithmetic error. The reader requested three clarifications.

[The revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/8690b56a1a863de83d3a5341e57f0f4f2150bc13) defines the local order test on a single constructor separately from the bounds on a full context and action lists. It spells out the filled, iterated right substitution in the shifted corollary. The general lower theorem allows both actions and all orders. The packaged upper witness fixes t and uses order three. Extending the upper witness to both policies at any bound at least three is immediate on paper by retaining the charged identity image and increasing the order bound. The verification section distinguishes those steps.

### Minimum and equality · C347

The size reader repeated the comparison on [b79f648](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/b79f64892f0edc9d3708313fccc5bdeeb9927d40), first challenging the two prices, the strict penalty for using fewer than d names and the equality characterization. The subsequent Lean check followed the higher head in [Rates](../bridge/TLCA12/ParameterRates.lean), the three applications of [Tariff](../bridge/TLCA12/ParameterTariff.lean), the [width charge](../bridge/TLCA12/ParameterHeader.lean#L34), the orbit permutation, literal wrap and [converse](../bridge/TLCA12/ParameterCanon.lean#L32). No mathematical discrepancy was found. [Policies](../bridge/TLCA12/ParameterPolicies.lean#L50) now packages the two binary rates at every larger bound.

The reader requested a direct link to the width charge, an explicit definition of k as the number of entries at the minimum theorem, and a reminder that a derivation costing exactly the final variable line uses only that rule. The formal statement uses the line cost, with the rule cases in [Equality](../bridge/TLCA12/ParameterEquality.lean#L15).

The three changes are in [66b6169](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/66b61691ef826f1165a00932bb17401aedbe0530).

### Arbitrary free kinds at order three · C348

A fourth reader started with [66b6169](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/66b61691ef826f1165a00932bb17401aedbe0530), looking for a reversal of quantifiers in the variable families or an unjustified descent to a shifted solution. The comparison with [0a121f7](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/0a121f7bb72d96f710474ddebe33d6decc01aa0b) found no discrepancy. [The family](../bridge/TLCA12/ParameterFamilyCost.lean#L17) chooses a dictionary for each reference list before choosing the ambient dictionary of instances. The reader followed this scope through [environments](../bridge/TLCA12/ParameterEnvironments.lean#L49), [binding](../bridge/TLCA12/ParameterBind.lean#L43) and [products](../bridge/TLCA12/ParameterProduct.lean#L14). An order-two argument need not be ready for every input at once. The [descent](../bridge/TLCA12/ParameterPerHole.lean#L38) includes depth zero. The [combined bound](../bridge/TLCA12/ParameterGrowth.lean#L31) gives lower bounds 22 at depth one and 37 at depth two. The reader requested clearer notation for the actual argument list, substitution on whole fillings and the identity assumption.

[The revised text](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/63b5142815ede134ab0b2627a52248afa6f83d18) explicitly defines the list of actual arguments, uses the entire shifted filling and keeps the identity on the right in the main statement.

### Occurrence counts, individual caps and a common pool · C349–C351

A fifth independent AI reader first inspected the source at [468df74](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/468df7423e389830f87e69607fea14180d2c6b47) and recorded the mathematical argument before looking at Lean. The reader checked the constants, cap and pool bounds, edge cases, transition at half-integers and the numerical example. The review identified three omissions in exposition.

- State the ambient hypotheses in the density result itself and specify the domain of a policy.
- Say exactly which normalized subtrees a dictionary covers and when references are shared. Spell out the specialization to the trace at right exponent zero with the identity as right action.
- Distinguish the first entry of a shifted list from the representative under examination. Applying the same substitution to both sides of the shorter equation gives the displayed equation for the shifted list. Powers of one action commute.

The reader checked the revised proof against the declarations on cancellation, references, coverage and distinctness. The [final revision](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/20368d77a2ed350ea895002e81641e2075c163a9) includes their remaining clarification on the identity specialization. No change to the formal claims. This was an AI review, with no independent human referee.

### Two actions · C352

A separate AI reader first checked the ordinary argument before reading Lean. The first pass asked for explicit quantifiers over open arguments, the carry at wraparound, the square on unused components, the depth-one charge and the two small depths with no earlier times. The revised argument supplies the comparison under arbitrary further substitutions, the wrap equation, the backward step for every component and the literal ground instance of cost 24.

The reader then compared the revision (SHA-256 `40e0650c12e4cb325013ccc5c57449cd949d5b1f1be096b213aba47c3f623dcc`) to [f80931b](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f80931bafaaf32ac35652ad22ee48dbb8bd12e7e). The order quantifiers, open arguments, arithmetic bounds, path and edge equations agree. The reader found no mathematical counterexample. Two useful equivalences were previously implicit in the available declarations. [The added lemmas](../bridge/TLCA12/ParameterExpanded.lean) state the two-context expansion equivalence and the inversion for a written derivation at some cost. The manuscript identifies where weakening is suppressed and labels the arithmetic-carry failure as a finite Python check. The same reader checked the revised proof and appendix (`b87946723b8e5f713b228efe18a48f15a9dcb565fed6acc21031ff996441a53d`, before updating the PDF link) against [dda9354](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/dda93546d1987d158ef155cc9b25cca859ab2648). All four queries were resolved. The reader also checked the single paragraph in the size paper that updates the open problem. The theorem numbers and mathematical argument there are unchanged.

### Proper observations and packing · C353–C354

An independent AI reader started with the ordinary paper, SHA-256 `fe04cf2a27b6a36f68d1800001853473e83ed2ba8df65197e75cc6d1ff2506fe`. The revision makes the neutral-head inversion precede the substitution of a closed dummy, states why both loads and capacities are multiples of the smallest demand, and spells out the depth-one solution, arity convention and the transferred size estimates.

The reader checked the revision (SHA-256 `00522de78957c7b899bbae22974cb8546cac9fe8ff4171755f9d522431929df4`) against [69e692d](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/69e692d43113297cb217eabd44e893b2052b90e0). They found no counterexample. They requested precise scope for words, functional suffixes, the two-action estimates and the meaning of “polynomial”. The revised text restricts every letter to order at most two over a register context, excludes the ground suffix, links the original cost lemmas and states that the bounds are for size. The [path selection](../bridge/TLCA12/ParameterSimulate.lean#L14) uses classical choice. The formal statement gives no time guarantee for computing the encoding. The reader confirmed the capacity arithmetic, the extra two arguments, the small starting case and the coefficient of the degree-ten bound.

### Joint paper and publication scope

An independent AI reader first read the joint argument (SHA-256 `46e06f52197fe0080f60c2810789f7db1dc24d2fbe815980fe8dead5e85a1d68`). They then checked it against the six technical manuscripts, the Lean declarations and [the two worked examples](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f6ead7a0af1972f55a8716797e91f14544704614). They confirmed the arithmetic, the order policies and the different constructions. They asked to state the conditional word comparison, the scope of the penalty, the meaning of the register kinds, the two uses of shifted fillings, and which asymptotic deductions are on paper. The revision states those conditions locally. The width article now reports the later written-cost results in place of its earlier closing question.

The reader then checked the revised joint text (SHA-256 `fd0f65284a126e52db1bff1b800f1e82b6203e8575666ccfc9b5ebd5fdffecd2`) and packing text (SHA-256 `b2a74909b7da411dc9734e032b1145495d515602587a03cb9d18ef073ed499dd`) before final link updates and typesetting. The reader confirmed the repairs. Arbitrary words are finite words of order-two actions. The second equivalence needs both words nonempty and tests all proper **target** types over the one-parameter context. The width penalty concerns only identity on the right through order two. These readings were independent AI reviews, not human refereeing. Neither the order-seven proposal nor any conjecture about optimal growth with two actions is a premise.

In the arity, size, use-count and two-action articles, the only source changes after their readings were the commit IDs of the cited companion PDFs. Page-by-page comparisons of the final renderings against the reviewed versions found no visual difference. In the width paper only pages 8–9 changed, both rechecked. The revised closing paragraph distinguishes the identity and two-action thresholds. The small examples and technical statements were retained. The packing article now specifies the unused entry as a constant returning the type ∀X:★. X, as in [the definition](../bridge/TLCA12/ParameterRelation.lean#L16). The notation for the write operation was renamed to avoid a LaTeX command clash. Three long lines were reworded. No theorem or numerical hypothesis changed.

## Formal checks

Lean 4.36.0, [Peng revision 2225ccc](https://github.com/Galuisss/fomega-typability-lean/commit/2225cccf2680b0c17fd527a4fefc0938a7318b00). PASS locally with `LEAN_NUM_THREADS=1` and `lean -j1 -DwarningAsError=true` on the new modules. The scoped runs reused built dependencies and made fresh exports on clean commits. Each used the project checker's package verification, declaration audit, Lean kernel replay and Nanoda. All passed. The only assumptions reported across the new roots were `propext`, `Classical.choice` and `Quot.sound`.

| Source commit | New files | Roots | Replayed declarations | Export SHA-256 |
| --- | ---: | ---: | ---: | --- |
| [3f43842](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/3f4384232aafa65ce7ea9d35bb918aa370790b0f) | 28 | 173 | 5,467 | `a48721c1556edd044edd735d40a22ff26f3602b132e0880d280999698131c239` |
| [a9692e1](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/a9692e153d919fccb454159bbc27b22d3e586e49) | 4 | 19 | 2,271 | `aa1b6284eb8885d78be2b4bb261fe538803733d57709660c1e303d218514ff3a` |
| [6c35cf0](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6c35cf0f6f45766ce134b6c51b2c0e0b5d42889e) | 17 | 104 | 3,112 | `61c93953578b50cb9458df66d9ed22aae32f9ae1ec7f1c579e2a2fbbd41d6144` |
| [4353a62](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/4353a62bd142a6b201ed4e80f68f8a7495469afe) | 4 | 24 | 3,137 | `622c204769467cb5ef8b60a65d60f2b170c89dc0970b8c74e5a60dd88e604500` |
| [97be17e](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/97be17eb85cc8091105b70fd6476fde1dd36c05e) | 11 | 56 | 3,935 | `4cdf3eec959c45f95e5838557f6ddf2d8e13c5924ae93d6c3e57b4d3263ce9c3` |
| [92c552f](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/92c552fe214e5e103f3e3890f924f9f24cdcf9f2) | 8 | 48 | 3,936 | `5f71df64eb47464f824afd8369c71bd3bc744f735a75103966be4827f0f47459` |
| [e83bbf1](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/e83bbf1fbfb6a9d69e942f0aa76201c777b045cc) | 10 | 43 | 2,880 | `014bc1cd70287a7f9ff315f83c9a0d23da87924ccb2f308fd3f7d4a8f5ed027c` |
| [9aee2b2](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/9aee2b261c4c88aa7f1aea78b975019ac0e51d4c) | 8 | 34 | 4,308 | `81a8eacd3eed201a2ac34a71f0d3d17392604253728899fe20e0cdf0bc2d25e2` |
| [0a121f7](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/0a121f7bb72d96f710474ddebe33d6decc01aa0b) | 10 | 40 | 4,242 | `e6a4d5df79b99de6cf11ba0d48b8d2c1f0e76e5e5ba462f2949bc8fb9d0446e6` |
| [6c131a9](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6c131a97bb3f1ecec710021de4c6ba60f866e5b1) | 5 | 15 | 3,919 | `47f0df5b783e540aca064cbf10b591428bcbaff663fadd6a659d99ef03a08047` |
| [d91785b](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/d91785b6b2ce8a1eefe6a5fe575a59e21f118af7) | 7 | 41 | 4,593 | `0e697a80d24229eae0dad33fd8548d71574d23e7ad1bbcff66662bb36c031f6a` |
| [2a7ea63](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/2a7ea6388999142191a3585daf184e0263346c59) | 5 | 23 | 4,700 | `ae86f549c125c73df63c57e7408545ccdd5eb4888bdbc0e48f27332655d252ce` |

Each row selects only the roots added in that batch. Dependencies overlap, so the last column of counts must not be added. At [95ef08d](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/95ef08d891724dd49c661ea8bfe855be158bc2d1) the union of the receipts matched all 424 parameter roots in [the checker](../bridge/check.py), without duplicates. The source hashes matched all 72 modules, and both aggregate imports compiled strictly. At [3a80ba8](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/3a80ba8fd7c7a8eaeb1ddc138ab3bfde04c5eeab) [hosted checks](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304#issuecomment-7734516057) passed on the same tree for those first 424 roots. The [hosted checks on ef0ea44](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304#issuecomment-7735567999) passed for the first 501 roots. The [hosted checks on 13d8792](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304#issuecomment-7737243189) passed for the first 556 roots. The twelve scoped receipts cover 620 roots in 117 modules with matching source hashes. Both aggregate imports passed locally. The official commands below export a larger set of dependencies, so the hashes for those exports can differ.

The [next hosted replay](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304#issuecomment-7739951899) covered the same 620 roots. At [866db31](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304#issuecomment-7741660803) the full hosted export covered 2,617 roots, including 783 under the parameter namespace. The 163 additional roots in 39 modules introduce the two-action construction. Lean and Nanoda replayed 18,078 declarations, export SHA-256 `8c654ae9bf6989d16512b84cff939510019217c33c130198375b57acd1fa47e8`. The local replay log for that group reached the checker verdicts, but the memory guard interrupted preparation of its receipt. We therefore use the full hosted receipt for those roots. The [hosted replay at 58e3ed1](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304#issuecomment-7745917570) covers 834 parameter roots. There were 51 further roots in twelve modules, including both supplementary equivalences. All previous dependency lists were unchanged. Lean and Nanoda replayed 18,196 declarations in all. Export SHA-256 `73518786121fe629819878aee1c3453bfd52127fb6c1778981e86d4e40031229`. I checked the [next clean export](https://github.com/mhenglein/TLCA-12-typability-hierarchy/actions/runs/49625576392) at [f6ee997](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f6ee997725f2b7e08affb4dafd7a2e922316a030) as well. Its merged tree was identical to the branch, all 2,668 root dependency sets agreed and the export digest was unchanged. [Reproduction](https://github.com/mhenglein/TLCA-12-typability-hierarchy/actions/runs/49625575807) and the [previous collection of articles](https://github.com/mhenglein/TLCA-12-typability-hierarchy/actions/runs/49625576011) passed. All 69 downloaded files matched that revision. This evidence covers the formal basis of C352, before the new article.

At [e80128d](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/e80128d189af943c05a07ce444dd4eec70da4711), [full Lean and Nanoda replay](https://github.com/mhenglein/TLCA-12-typability-hierarchy/actions/runs/49662306548) passed with 2,727 audited roots, including 893 in the parameter namespace, and 18,342 exported declarations. GitHub tested merge `b3e00091212eb7a2554f3fd69d5fca637b5d5c6a`, tree `f554145360dd29f7f1c4deb18b876eec4e6fe028` identical to the branch. Only propext, Classical.choice and Quot.sound occur. Export SHA-256 `f9e8df62682c483ee82f7101a4745c0dd843d7a06c676a4de692b996a41a592b`. [Clean research reproduction](https://github.com/mhenglein/TLCA-12-typability-hierarchy/actions/runs/49662306529), [LaTeX](https://github.com/mhenglein/TLCA-12-typability-hierarchy/actions/runs/49662306546) and GitGuardian passed. All 71 downloaded publication files matched that revision. The dependency lists for all 2,668 earlier roots agree with the preceding audit. The difference is precisely the 59 new declarations in the 13 packing modules. In total 893 roots in 181 parameter modules were checked. The two new articles were prepared after this proof run. Their combined publication check is recorded on [PR #310](https://github.com/mhenglein/TLCA-12-typability-hierarchy/pull/310).

## Direct checks

- PASS for [11 Lean evaluations](../experiments/parameters/Boundaries.lean) including an empty list, bare names, a self equation, impossible pairs, the first two positive depths and the double example.
- PASS for the [independent Python model](../experiments/parameters/check.py) at depths 0–10. It checks both carry values on all addresses, the cycle equation, distinct subtrees, exact total costs and forced middle fillings under two numberings and a deliberately broken wraparound.
- Exhaustive only within the stated small class. Each ground image is one variable or its duplication and the starting type is a variable. The search tests delays 1–4.

| Width | Ordered pairs tried | Commuting | Delays found |
| ---: | ---: | ---: | --- |
| 1 | 4 | 4 | 1 |
| 2 | 256 | 82 | 1, 2 |
| 3 | 46,656 | 2,262 | 1, 2, 3 |

- PASS for [blocked fillings](../experiments/parameters/blocks.py). A separate interpreter evaluates named closures at 150 choices of depth, cap and width through depth nine. It tests each raw charge, the two readings and the use bound. The moved price substitutes the **upper bound** for the size of the shift, so the total estimate is conservative.
- On all 296,674 allocation vectors with 0 ≤ uᵢ ≤ n for n = 1–5 and widths 1 through n+1, the coordinate and sum minima under the integer power constraints agreed with the predicted vector. The affine maximum also matched the direct sum at 4,225 pairs with 0 ≤ n ≤ 64 and 1 ≤ b ≤ 65. These checks enumerate integer vectors, not all type expressions.
- PASS for the independent [two-action check](../experiments/parameters/moving.py). For two carry implementations, 1,982 open squares per version and 10 pattern pairs per version passed. Another 1,403 squares and 8 pairs passed with the first bit already exposed. Removing the expansion from the arithmetic carry variant failed at an open two-argument symbol. This concerns a distinct question with t allowed to move.

- PASS for the [panel and prefix checks](../experiments/parameters/packed.py). The script uses sorted dyadic intervals and evaluates open expressions under lexical closures. All 20,592 arity and target cases, the empty-word and unrestricted-source counterexamples, and 245 decoded word comparisons at seven depths passed. The earlier failed decoding attempt is recorded in the [working note](../notes/2026-12-14-parameters.md).

- PASS for the [two worked examples](../experiments/parameters/examples.py) on [f6ead7a](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/f6ead7a0af1972f55a8716797e91f14544704614). At n = 2, t identity, the cycle costs 19 + 24 = 43. The four-leaf decision table costs 154 + 1,296 = 1,450. Its 53 filling symbols happen to equal the general lower bound on **total** cost for a single parameter here. There is no claim that the table is optimal. At n = 4, the two-action example has register weight 36. The 24-entry certificate costs 2,135 and the six-input register costs 94,180. The latter checks both composite images, the judgement, the register arities and the tree cost.

The bounded checks exercise the formulas and examples. They cannot prove minimality or termination on general input.

## Reproduction

Use Python 3.12, the pinned Lean toolchain and the [LaTeX dependencies](../paper/README.md). From a clean committed tree run the following. The full bridge check includes all offsets roots, so no second full replay is needed.

```sh
python3 scripts/reproduce.py --output "$(mktemp -d)/checks"
python3 experiments/parameters/check.py
python3 -B experiments/parameters/blocks.py
python3 -B experiments/parameters/moving.py
python3 -B experiments/parameters/packed.py
python3 -B experiments/parameters/examples.py
LEAN_NUM_THREADS=1 python3 bridge/check.py --consequences
(cd bridge && LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true ../experiments/parameters/Boundaries.lean)
python3 paper/build.py --check
```

For just this area use `python3 bridge/check.py --offsets` in place of the full command. The [issue](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/304) records the exact reviewed branch and hosted checks separately. The scoped local receipts above do not certify any later merge into main.

## Publication checks

Each new editable article was built from an extracted clean source package with Tectonic 0.17.0 in deterministic mode. All 74 pages were rendered and visually checked, including changes after review. All 250 pinned local links were checked against their Git objects. The 187 distinct commit/file pairs still have the same bytes. Existing papers retain their original paths. The [standalone ZIP](../output/latex/tlca12-sources.zip) includes the bibliography, local style and [build instructions](../paper/BUILD.txt). Its 37 entries match all 34 editable articles and their three support files.

| PDF | Pages | Distinct URLs | PDF SHA-256 |
| --- | ---: | ---: | --- |
| [Width](../output/pdf/parameter-width.pdf) | 9 | 37 | `f7ed1d58c488c747bad13285d293078de2b5f386f32dc8012585cd87cad673b9` |
| [Arity](../output/pdf/parameter-arity.pdf) | 9 | 32 | `3de8520405eb467c1f15826b8f27b7861c505b1855579ae47e70d4147ff32ae6` |
| [Size](../output/pdf/parameter-size.pdf) | 16 | 68 | `4f0a260ddd786f714ce1973873c500fecff8af739b3a410045b99d94ab1bb229` |
| [Use counts](../output/pdf/parameter-reuse.pdf) | 11 | 35 | `eb9e27a455ff7b9a58371613b04deb13810db3acd0b89486298db05517d847c4` |
| [Two actions](../output/pdf/parameter-actions.pdf) | 10 | 34 | `eda5adff0c83a8dcb737412d175a051e893a21db962c40415815e3b1c26af960` |
| [Packing](../output/pdf/parameter-packing.pdf) | 10 | 39 | `ea5bac20fef64edee87faefe474b58d43cb8861c5d04cd1ee27549657b7cefbf` |
| [Joint result](../output/pdf/parameter-compression.pdf) | 9 | 34 | `70c39c757888baedcf4dee6d63818d0ab789d7c0cccd12936c7685ab33512df8` |

The [complete source package](../output/latex/tlca12-sources.zip) has SHA-256 `f83d5cf6655dae6649125437b5ebe740bb2a178317e319db8e4116dd63255c53`. The final editable files have the following hashes.

| LaTeX | SHA-256 |
| --- | --- |
| [`parameter-compression.tex`](../paper/parameter-compression.tex) | `a2318c7cd9553885c2f20427086f916dd3375d14a4e94894246a7ac04c9450d1` |
| [`parameter-width.tex`](../paper/parameter-width.tex) | `d7b69f23913dff5a4ce9ef8512b687e29178e5179f131e2a4dffa9eeae4a7564` |
| [`parameter-arity.tex`](../paper/parameter-arity.tex) | `03fcb38166ae20a888eacb1c1253ff54248647cd1c48dfb2793c80f3a17c5ab8` |
| [`parameter-size.tex`](../paper/parameter-size.tex) | `45cf38a8d3b416e352bc60f0a2a1319d8fb753c52760227b51eacb2600a7c37e` |
| [`parameter-reuse.tex`](../paper/parameter-reuse.tex) | `87e60084a1235830bf34a0c51724bbcc66520f17a76af46a5067e25d465c8b61` |
| [`parameter-actions.tex`](../paper/parameter-actions.tex) | `1a45e9642d63f6161e87905242475bfbf7d3529e52d79fd057f3bf3a52869dfc` |
| [`parameter-packing.tex`](../paper/parameter-packing.tex) | `6c83836a92104979ac408ac92d1546f1bae8f3e08ec2ff5f97d6b8b29ed23ac9` |
