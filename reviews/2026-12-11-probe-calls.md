# Review of extended prefixes and applied uses

The [test](2026-12-11-probe-calls.lean) puts a fresh binary constructor and an ordinary variable on opposite ends of the original list. Its original type refers to both copies of the list. The [transport theorem](../formal/FrontierResearch/Lowering/ProbePadding.lean) chooses a new input type before the lambda and term context. The domain change is justified by a lookup followed by substitution in the body of a literal lambda.

For [C185](../research/claims/C185.md), `Valid` requires an actual application, and `Replays` keeps its result. The declaration is inserted before the old local slots. The proof shifts the original lambda to avoid capture. The new declaration types N in a nonempty uniform context. Applying the family theorem in unrelated client contexts does not by itself give a single larger program.

The client checks that separate original operators can use exactly P and Q. It also checks their incompatibility as fixed requests. For the first two calls it builds a whole original program, with the same bound variable used twice and a continuation that receives both result types. The third call uses a free result variable after generalization and instantiation. The client invokes `programs` with one uniform term context, so the actual N can also supply the common declaration on that third call. The new operator types can differ from the original P and Q.

Run `lake build` from `formal`, then `lake env lean -t 0 ../reviews/2026-12-11-probe-calls.lean`. [Padding checks](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/159) · [Family checks](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/160)
