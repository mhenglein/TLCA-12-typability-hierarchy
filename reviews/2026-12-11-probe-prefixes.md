# Review of the two inner prefixes

[Q154](../research/questions/Q154.md) asks for a necessary condition on the result of the original unreduced N. [The theorem](../formal/FrontierResearch/Lowering/ProbePrefixes.lean) accepts an arbitrary Fω derivation and a kinding proof for each term assumption. It does not require the one-name test context or a first-order source. The two blocks r are independent binders. Equality of their kind lists permits different references to their variables.

The key check is the order of operations. In the call to I the substitution touches the ambient variables and the inner argument list. In the self application it touches the middle list. The proof under both prefixes checks all three index ranges before it reflects the arrow shape. Only then does it recover exact kind equality. The shared theorem chooses r before any type at a use is fixed.

The [client](2026-12-11-probe-prefixes.lean) constructs N at a variant of Q with a unary constructor binder. It pairs this with the original Q to disprove sharing even though the binder counts agree. Another test exchanges two kinds. It also checks P, and performs higher-order generalization followed by an actual higher-order instantiation. That last binder is unused. The proof of necessity does not assume vacuity.

Run `lake build` from `formal`, then `lake env lean -t 0 ../reviews/2026-12-11-probe-prefixes.lean`. [Revision and checks](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/154)
