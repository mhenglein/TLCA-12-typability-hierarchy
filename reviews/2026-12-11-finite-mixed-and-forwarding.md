# Review of finite observations and higher-order clients

The TLCA question quantifies over every raw Fω-typable term. The new positive results inspect particular source proofs and keep the raw term. The equivalence for erasing wrappers quantifies over all closed source-typed payloads. Its proof uses the repository’s open-term closure theorem. [Original problem](../research/problem.md) · [Forwarding equivalence](../research/claims/C137.md)

| Result | Evidence and limit |
|---|---|
| Finite mixed inputs | The structural inverse is uniform in the length of the list and the number of binders. An independent client supplies a β-redex spelling of the identity and a duplicate normalized row. It opens a binder and checks the source admits a single declaration. The implementation’s two-fixed-input client additionally requests two distinct result types from the same producer. [Independent client](2026-12-11-computed-and-finite.lean) · [Two-call source](../formal/FrontierResearch/Lowering/FiniteMixedClients.lean) |
| Marked variables | A separate exact-revision client marks two variables, shifts them under a term lambda and reconstructs an ordinary Fω proof. The two-position example uses first-order declarations. The distinct higher-order arguments and the unrepresentable intermediate come from the nested K program. [Two-position client](2026-12-11-replacement-client.lean) · [High argument](../formal/FrontierResearch/Lowering/ReplacementConsumerExample.lean) |
| Computed calls | The whole-client check accepts a nested single-use redex and rejects a typed duplicating computation. The rejected expression reduces to the marked variable by unrestricted β-steps. The general replay takes an unrestricted Fω endpoint. Its source term context must be well formed. [Computed client](2026-12-11-computed-and-finite.lean) |
| Unrestricted erasure | The separate file instantiates the fresh-type theorem at an open proper type. It checks an inhabited closed payload and a divergent payload; both wrappers reduce to identity. Only the inhabited control supplies the Fω premise of the collapse equivalence. [Boundary checks](2026-12-11-forwarding-boundary.lean) |

A separate review of the finite case checked the two calls under the same declaration, the proper-kind collision between A and S U, and the restriction to ordinary instantiation inside the producer. The original single-input client also checks that an arbitrary free unary input is rejected. [Finite proof](../formal/FrontierResearch/Lowering/FiniteMixedClients.lean) · [Single-input client](2026-12-11-mixed-observations.lean)

A further independent client checks two higher-order calls whose raw subject is f x. The operator and its operand each have one declaration. Allowing every closed source-typed operand makes this case equivalent to the full conjecture. The reduction places an erased payload inside the operand. [Returned function](2026-12-11-returned-function.lean)

All statements use constructor β-conversion. A source type can change under the projection into F₁. The recovered ordinary Fω proof retains the exact intermediate type. The application whose computed result is itself a polymorphic function is tracked in [Q113](../research/questions/Q113.md).

From `formal/`, run `lake build`, then run `lake env lean` on the linked standalone clients. From a clean committed checkout, run `python3 scripts/reproduce.py --formal --output /tmp/tlca12-finite-mixed` at the repository root, using a new output directory. The issue threads record the released revision and the hosted audit results.
