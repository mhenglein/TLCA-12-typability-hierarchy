# Review of the open declaration test

[The client](2026-12-11-probe-programs.lean) uses one source binder H with two closed monomorphic unary inputs. The type of N already mentions X before Z is bound. Under Z the same X is at index 1. A term lambda binds k, so x is now in term slot 1. The lookups choose distinct higher-order constructors. Two beta steps on each observation yield the requested output. The result depends on both X and Z.

The concrete trace builds the two calls under k, marks both lookups, then closes Z. The final theorem gives both original syntax judgments. It would be insufficient to show two individually typable copies of N. [The program proof](../formal/FrontierResearch/Lowering/ProbePrograms.lean) uses one declaration across the marked uses. The uniform target context has the same number of term slots and every replacement is a closed first-order type. The coverage predicate still limits the unmarked parts of the client.

Run `lake build` from `formal`, then `lake env lean -t 0 ../reviews/2026-12-11-probe-programs.lean`. [Revision and review evidence](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/158)
