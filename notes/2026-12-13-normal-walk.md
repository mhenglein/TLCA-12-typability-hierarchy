# Can every repeatable walk force the hierarchy with normal definitions?

## Target

Take a nonempty closed walk of actual slots in the two-sided diagram G of C273, with arbitrary revisits, and require two consecutive prefix-replacement traversals as in #270. Does every positive least order have one total β-normal witness simultaneously for all pointwise predicates between ordinary sharing and the full variable tests? No restriction to schedules or simple circuits.

## Proposed route before implementation

The two lists of bindings in #270 ensure shared declarations, but introduce redexes. To avoid them use a Church tuple directly. At each copy replace the selected variable by its projection from the old slot. A projection of a variable is neutral, so normality should hold even with repeated occurrences. Use the simple circuit program on the expansion in #270.

1. Invert a raw Church tuple under an arbitrary result type. Each field appears once in the tuple, independently of the selector. Recover a type for each with a derivation for the tuple of variables at the exact output type. In a final type generalization close the field types over the fresh kind, then reopen them under the binder. This is an inverse to substituting the independent fields. It does not assume the output was a Church type.
2. The ordinary solution for the expanded circuit should type the projected fields on the base by substitution and packing. For the converse focus only on the selected slot of each active copy. Ignore the others and act on the entire field derivation by the taking word. Substitute the original edge judgement and then the supplier's typed tuple of variables after its giving word. Every occurrence of the selected projection now reduces to the same variable. This avoids imposing a common intermediate type on unrelated uses of a projection. Derive the circuit comparison at every active copy.
3. Compose these comparisons directly around the selected lap. Recover the compatible arrow and use C268 and Peng's witnesses as before. Alternatively make a full expanded variable-test solution by weakening active and inactive fields with different inputs, only if unused requests can be given valid declarations. Do not assume the latter. Check the two opposite slots where no simple circuit can be repeated on the base. Verify empty lists, index shifts, type substitution and all bounds.

This targets the hierarchy for normal witnesses. It would not show a normal compiler for arbitrary programs with many independent input words or necessity of a repeatable walk. Use strict checks, full replay, two independent readings and editable publication as in #270.

## Outcome

[The stronger theorem](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/06b6378d35a0a9403fac1c8bdc67cf822f45850b) holds for every walk in the question. The ordered slot list, term labelling and substitutions used for each lower-bound comparison are all accounted for. No dummy declaration is needed for unused requests in the recovered expansion. The proof extracts just the active comparisons. Only the original target typing must satisfy every one of its port tests.

### Two failed shortcuts and their repairs

1. Ordinary application inversion can lose the final result through implicit type rules. The [stronger lemma](../bridge/TLCA12/WalkNormalApply.lean) extracts two premise types and a typing of their variable application at precisely the original result. At a final generalization, generalize both intermediate types and reopen both variables at the same fresh parameter. Apply this twice to the selector in a pair. Keep the actual selector derivation. It need not use the variable rule alone.
2. Typability is preserved by reduction, but this alone cannot transport the lower bound from a program with bindings to its normal form. Recover a type per output component directly. Substitute into each entire field at the selected port before reducing any projection. Repeated uses can have different intermediate types, since the supplier tuple is substituted into the full derivation at its one declared type.

### Checks on the hypotheses

A projection of a variable has a variable head. Replacing a variable by a term with a lambda head could create a redex. Projection of the supplier tuple is allowed to reduce in the proof. No such tuple is supplied at the head of a projection inside the original raw program. Empty tuples use the closed identity. Under the new head declaration the tail shifts by one slot. Generalized tuple typings are handled by exact application and pair inversion. See the [review](../reviews/2026-12-13-normal-walk.md).

The resulting normal two-slot program disproves necessity of successful simple circuits even when all witnesses must be normal. It does not establish necessity of a repeatable closed walk. The use of a single selected port for each component also leaves the normal analogue of the full translation in [C284](../research/claims/C284.md) open. [C286](../research/claims/C286.md) records the exact scope. See [#260](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/260) for the unrestricted criterion.
