# Type requests at a critical head

Work on Q116 and Q117 began at `2e79e62`. The term, reduction relation and F₁ typing judgment are the ones in the approved problem statement.

## Route

Start with any F₁ typing of the head contractum including all its trailing arguments. Give free term variables the same closed declaration ∀X.X. Under each ordinary lambda, remove the extra assumption when reading a copy of the operand. Under type generalization, close the requested type over the local kinds. Concatenate requests at an application. Record one request per occurrence of the bound variable, including repeated identical types.

At each marked occurrence, reopen its closed request. If one type of the operand serves all requests by lookup, restore the original application at the same outer result. A critical head precludes any such choice. Test whether folding binary upper bounds suffices to join a finite family. Check carefully whether a conflicting pair consists of two original requests or involves an intermediate bound.

## Falsification and review

Give a free binary operator two copies of the identity. Independently type the copies at a symmetric and an asymmetric arrow, then look for a different typing of the unreduced program. Test a copy underneath both kinds of binder, an erased argument, three uses, an open operand and trailing calls. Check these against the exact public declarations and replay the committed source from a clean checkout.

## Result and evidence

Completed the mathematical investigations of Q117–Q120 and Q122 from base `2e79e62`. Q116 and Q121 remain open. The first request that breaks finite sharing yields an incompatible pair of operand types. In the exact two-use case both are actual requests. An explicit pair can fail even in Fω while another typing of the same term at the same result succeeds. This counterexample to universal agreement motivated the existential formulation of Q121. [Two-type obstruction](../research/claims/C144.md) · [Source agreement and control](../research/claims/C146.md)

A normal contractum determines a canonical F₁ type of the unreduced positive-use call. The parallel version admits nested duplication and gives an exact executable test for a normal endpoint in one non-erasing development. A different argument restores any fully applied use of I or K in its original well-formed context and at the exact original result. These results use only reductions of the raw term and explicit F₁ typing rules. [One head](../research/claims/C145.md) · [Parallel development](../research/claims/C147.md) · [Fully applied occurrences](../research/claims/C148.md)

## Reproduction and remaining question

Use `python3.12 scripts/reproduce.py --formal --output /tmp/tlca12-review` from a clean checkout, with a new output directory. From `formal/`, run `lake env lean -t 0 ../reviews/2026-12-11-source-alignment.lean` to replay the pair and the successful alternative. The other clients and their scopes are in the [revision review](../reviews/2026-12-11-critical-demand-review.md).

Try a body with a fully applied call and a bare occurrence of the same supplier. It must either admit an alternative compatible typing or force every compatible choice to fail. One fixed typing, and a binary factorization that reduces to an already failing subject, cannot decide this. The [1993 source audit](../sources/ghr93.md) records separately which historical restrictions remain unverified.

Q123 sharpened the projection case. Even one argument gives a constant lambda whose typing survives reinstating the original call. Lean checks the exact raw test, a polymorphic partial application, and a bare value of K that its usual W cannot type even in Fω. The original bare program succeeds with another declaration. The remaining I/K search therefore requires a bare occurrence and must account for alternative declarations. [C149](../research/claims/C149.md)
