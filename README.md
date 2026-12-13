# TLCA 12 · The Fω typability hierarchy

**Yes. Every pure λ-term typable in Fω is typable in F₁.** Xuyang Peng proved this for open and closed terms. Even the unreduced applications stay in place. The types of the free variables and the result can change.

[Read the four-page companion](output/pdf/why-higher-order-types-can-disappear.pdf) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Check the theorem](bridge/README.md) · [Independent review](reviews/2026-12-12-companion.md)

## How can two calls share a declaration?

Suppose one use of the identity needs `A → A` and another needs `B → B`. We can give it one type, `∀c. (c A B) → (c A B)`. The first projection chooses A at both ends. The second chooses B at both ends. The arrow is visible even before either choice. [Peng combines the requirements of the callers](sources/peng26.md) even when they supply different higher-order constructors.

There is a sharp limit. For [one short closed term](research/claims/C260.md), Fω lets the result feed straight back into the input. F₁ can type that same term, yet **no** F₁ type of the form `B → B` works.

## What is proved here?

[Xuyang Peng, *Collapse and Separation in the System Fω Typability Hierarchy*](https://hexagonmath.org/pdf/2612.01358v1) supplies both mathematical results and the [upstream Lean proofs](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00). The companion’s two examples grew out of [our own attempt to solve Problem 12](HISTORY.md). We now check Peng’s proofs against the [original local definitions](research/problem.md).

| Result | Lean |
| --- | --- |
| Same-term typability, including open terms | [collapse and typable_iff](bridge/TLCA12.lean) · [binary choices](bridge/TLCA12/Saturated.lean) |
| The first separation above order one | [M₁ and both judgments](bridge/TLCA12/Boundary.lean) |
| Worked examples | [One declaration, two uses](bridge/TLCA12/Paper.lean) · [the final identity](bridge/TLCA12/Last.lean) |

## What does higher order add?

The following investigations build on Peng’s theorems in his intrinsically kinded Curry system. They concern simultaneous judgments and the sizes of proofs.

| Question | Result | Standalone paper |
| --- | --- | --- |
| Can many clients keep one declaration per producer? | [Any finite acyclic system lowers to order one](research/claims/C262.md). On every cycle normal programs can force any finite order. | [When types feed back](output/pdf/when-types-feed-back.pdf) |
| When do prescribed arrow shapes restore the guarantee? | [Exactly when they meet every cycle](research/claims/C263.md). Leaves hide their arguments and the shapes allow unused quantifiers. Labellings may include external inputs. | [Where an arrow shape breaks a cycle](output/pdf/arrow-shapes.pdf) |
| Can free type names stay distinct? | [Literal ground assignments](research/claims/C266.md) survive when they meet every cycle. For simple arrows the result allows uniform padding. [Review status](STATE.md) | [Which type names can stay fixed?](output/pdf/keeping-type-names.pdf) |
| How much can a shorter proof save? | At fixed orders s > r ≥ 1, a quadratic source proof can require a tower of s−r exponentials at the target. This counts unshared explicit proof trees. [Explicit size](research/claims/C264.md) · [Normal height](research/claims/C265.md) | [The cost of lowering constructor order](output/pdf/the-cost-of-lowering-order.pdf) |
| Does the gap survive full sharing of syntax and proof steps? | [Yes](research/claims/C267.md). A linear source table, optimal up to a fixed additive constant, can still require a tower at the lower order. | [How much can sharing save?](output/pdf/sharing-proofs.pdf) |

## Papers and editable sources

| Paper | LaTeX | PDF | Lean replay |
| --- | --- | --- | --- |
| Why higher-order types can disappear | [Source](paper/why-higher-order-types-can-disappear.tex) | [PDF](output/pdf/why-higher-order-types-can-disappear.pdf) | `--consequences` |
| When types feed back | [Source](paper/when-types-feed-back.tex) | [PDF](output/pdf/when-types-feed-back.pdf) | `--networks` |
| Where an arrow shape breaks a cycle | [Source](paper/arrow-shapes.tex) | [PDF](output/pdf/arrow-shapes.pdf) | `--interfaces` |
| Which type names can stay fixed? | [Source](paper/keeping-type-names.tex) | [PDF](output/pdf/keeping-type-names.pdf) | `--colors` |
| The cost of lowering constructor order | [Source](paper/the-cost-of-lowering-order.tex) | [PDF](output/pdf/the-cost-of-lowering-order.pdf) | `--cost` and `--height` |
| How much can sharing save? | [Source](paper/sharing-proofs.tex) | [PDF](output/pdf/sharing-proofs.pdf) | `--shared` |

[Build all papers](paper/README.md) with `python3 paper/build.py` after installing the listed dependencies. The [local LaTeX style](paper/tlca12.sty) is shared across papers. Use `python3 paper/build.py --check` to compare the committed PDFs.

## Verify the answer

With Git, Python 3.11 or later and Lean 4.36.0, run this from the repository root.

```sh
python3 bridge/check.py --theorem
```

Lean and Nanoda replay the same export. Omit `--theorem` for both results. Use `--consequences` for all examples and corollaries. [How to check a receipt](bridge/README.md) · [Latest proof runs](https://github.com/mhenglein/TLCA-12-typability-hierarchy/actions/workflows/bridge.yml) · [Reproduce a release](docs/reproduction.md)

## Further reading

- [Current state](STATE.md) and [all 30 original issues](research/closeout.md) separate settled questions from stronger ones.
- [Literature](sources/literature.md) · [BibTeX](sources/references.bib) · [Source checksums](sources/checksums.md)
- [Earlier research](HISTORY.md) · [Research index](research/INDEX.md) · [Contribution guide](CONTRIBUTING.md)

The original [1993 condition](sources/ghr93.md) remains a historical question. This proof does not require it. The project began with the [frontier research template](https://github.com/mhenglein/frontier-research-template).
