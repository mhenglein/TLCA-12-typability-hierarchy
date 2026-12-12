# Peng 2026 · How a single declaration can serve two calls

Xuyang Peng, [*Collapse and Separation in the System Fω Typability Hierarchy*](https://hexagonmath.org/pdf/2612.01358v1), Hexagon 2612.01358v1, Theorem 1.1. [Lean source](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) · [Local comparison](../bridge/README.md) · [Checksums](checksums.md). Inspected on 12 December 2026. This is a preprint. The formal comparison uses the commit below independently of the paper’s publication status.

## Why the argument works

The difficulty is the same variable used twice. Its two occurrences can ask for different instances of one high-order type. Giving each occurrence its own type would lose the one declaration required by the binder.

Consider two ordinary types A and B. Let c be a fresh binary operator. The type `c A B` becomes A under `λX Y.X` and B under `λX Y.Y`. The key is **where to make this choice**. For instance, combine the two observations `A → A` and `B → B` as

```text
∀c. (c A B) → (c A B)
```

The arrow is visible even before a choice is made. The two appearances of c make the same choice at the input and output. Each use of the declaration may instantiate c differently. This is a simplified illustration of the example in §6.2, omitting extra quantifiers. It does not itself prove the general case.

Under a universal binder the two uses can choose different higher-order constructors. The types being observed then vary too. Peng constructs a family indexed by the choice, together with compatible tests for its varying members. A test describes what the caller needs. For an arrow, the argument supplied and the test of the result determine a test of the input. This lets an application agree on its intermediate type. Lemma 5.2 and §§6–7 explain how to combine tests, recover either one by projection, and get a finite typing derivation. This is why merging a fixed table of observed types alone would miss the hard part.

## Exactly what we use

- [Theorem 1.1](https://hexagonmath.org/pdf/2612.01358v1#page=1) leaves the pure term intact. The term context keeps its length. One free ground constructor variable suffices. A term declaration or result type may change.
- The external [Curry-style input](https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/FomegaCollapse/Source.lean) carries kinding intrinsically. [`binary_collapse` and `collapse`](https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/FomegaCollapse.lean#L41-L51) produce a restricted derivation and its ordinary typing consequence. We import the latter. [`Has.toRanked`](https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/FomegaCollapse/FirstRead.lean) reads it at order one. The [local proof](../bridge/TLCA12.lean) checks the full repository predicates.
- The paper also separates the orders if one requires a type of the form `A → A` (Theorem 1.2). We check [the first separation above order one](../research/claims/C260.md) in the original local definitions. The whole sequence and the height bounds are outside this comparison. In particular the main result does not decide every question about an exact result type, an endomorphism or a prescribed replacement for H.
- The [1993 announcement](ghr93.md) concerns a restricted transformation of a given derivation. Peng’s theorem makes no use of the condition omitted from that announcement. It cannot tell us which derivations met the historical condition.

## Provenance

Peng proved both collapse and separation. The raw-to-intrinsic translation, conversion comparison, return to F₁ and tests are this repository’s contribution. The pinned external commit is `2225cccf2680b0c17fd527a4fefc0938a7318b00`. The PDF references the same repository on p. 3. This project records its URL and checksum and fetches the external Lean package through Lake. It does not redistribute the PDF or external Lean sources.
