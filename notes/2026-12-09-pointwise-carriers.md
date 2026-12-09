# Deriving a function declaration from its two source types

9 December 2026. A003, Q034. Base `f70d0f68717dd0ed4039b15c33787aaff9b97eae`. [Issue claim](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/34#issuecomment-7552513368)

## Question and proof route

Given the source domain A, the source result B, and the raw body m in λp.m, determine a common F₁ declaration for the implementation and its callers. This attempt covers bodies that use p at the observation currently requested of their result. Such a body may rearrange its inputs, use p several times, or ignore it.

Normalize A and B. If each starts with a universal over H of kind (★→★)→★, put their bodies on the two sides of one arrow under a single H. Read the arrow using the existing finite-family reader. This collects distinct external unary inputs from both sides. A missing high prefix, an unsupported body, or a failed body check yields no result.

Replace each distinct H Gᵢ by a fresh proper type Zᵢ. Check m once with p at its input pattern E(Z⃗) and the requested result T(Z⃗). In Fω, instantiate the Zᵢ with H Gᵢ in the result's binder and use p at this H. In F₁, replace them with Cᵢ A⃗, where Cᵢ are the outer selectors and A⃗ are the proper coordinates bound in the result. The one declaration for p works at these coordinates. Close the output coordinates and then the selectors. Each step preserves the lambda term.

At a call, take the constructor equalities after source specialization. Use projections into a common width, then recover the grouped result at the caller's width. Check that a second function can take this computed result as its own argument. Test unequal patterns, a repeated occurrence, an output-only slot, and a call where specialization identifies two slots.

## Scope and validation

The check of the raw body uses variables, applications with a known function head, and lambdas checked at an arrow. Constructor normalization concerns types only. There is no search over possible target declarations. An arbitrary higher-order source function can query its argument at an unrelated H or make a type choice under a new binder. Those cases need further work.

The joint reader, selector proof, and two-call program compile together at [9b6d995](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/9b6d995). Self-application rules out the selector declaration at every width. The one-observation equivalence handles that boundary inside Fω. At two fixed inputs, an exact test identifies every ordinary output pair obtainable from a single observer. [Claims and scope](../research/claims/C039.md) · [Independent readback](../reviews/2026-12-09-pointwise.md) · [Two-input criterion](../research/claims/C043.md)
