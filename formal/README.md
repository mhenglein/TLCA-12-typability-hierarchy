# TLCA Problem 12 Lean lane

The Problem5 namespace preserves the raw term and type syntax used by the
TLCA #5 development. Problem5.F1 defines a Curry-style order-one fragment.
Its first-order kinds are * and curried arrows with * domains, so
* -> * -> * is admitted while (* -> *) -> * is rejected. Generalization,
instantiation, and conversion use this restricted kinding. The family proof
from #5 is replayed in Problem5.F1.Q010 for every m,n, including zero.

The conversion relation is context-and-kind indexed. Its reflexivity, beta,
symmetry, transitivity, and congruence constructors preserve a fixed `d` and
`k`; beta checks the body, argument, and reduct. The theorem
`Problem5.F1.conv_wellKinded` gives endpoint kinding, and the Q010 replay
constructs those witnesses at every conversion site.

The pinned toolchain is Lean `v4.33.1`. From the repository root, run:

```sh
python3 scripts/check_formal.py
```

The check builds the package, checks the runtime version, audits every
declaration listed in `formal/audit.json`, and runs `lake env leanchecker
FrontierResearch` against the compiled `.olean`. `leanchecker` replays the
compiled declaration through Lean's kernel; it does not replace an independent
mathematical review.

When adding a reviewed formal claim:

1. Put definitions and theorems in a named module under `formal/`.
2. Add an `#print axioms` line for the declaration to `AxiomAudit.lean`.
3. Add its fully qualified name, source module, and permitted axioms to
   `formal/audit.json`.
4. Record the exact statement, quantifiers, hypotheses, and semantic mapping in
   the relevant research claim and review files.

The audit inventory is intentionally explicit. A declaration is not covered by
the formal check until it appears in both the Lean audit module and the JSON
inventory. A passing build or kernel replay does not promote a conjecture to an
established research result. The embedding theorems in
Problem5.Embedding show that every F1 derivation reuses the same subject and
is an Fω derivation. They do not prove the universal Fω-to-F1 collapse.
