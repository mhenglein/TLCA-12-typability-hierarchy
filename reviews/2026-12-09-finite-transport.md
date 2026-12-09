# Independent review of finite-scheme transport

The review covers the normalized finite-scheme reader, the raw proof checker, the closed identity obstruction, and the parameterized repair. The approved problem asks whether the same raw term has *some* F₁ typing. It permits a different context and result. [TLCA #12](https://tlca.di.unito.it/opltlca/opltlcasu19.html) · [Project statement](../research/problem.md)

## Source trace and empty target

The Fω identity has a closed derivation at (∀X.S(X))→S(U). The term body performs a single ordinary type instantiation on its bound variable. Under the fixed translation, the source of the target arrow has an explicit identity inhabitant. The target of that arrow is ∀B.∀A.A→B, which has no closed F₁ inhabitant. Applying an alleged inhabitant of the arrow gives a contradiction. This refutes preservation of that arrow for *every* possible target term. The original raw identity has many F₁ typings. [Formal statement](../formal/FrontierResearch/Lowering/TransportRead.lean)

## Capture and repeated use

The open-family theorem moves each input beneath H and every internal binder before use. Ordinary parameter substitution and high substitution are separate steps. A column may be identified or permuted by using each old variable at its chosen new variable under fresh ordinary binders. The proof shifts the live context. The arbitrary-computation rules require matching source and target declarations. The two-use theorem constructs both judgments from source kinds, and the closed example supplies the actual producer K. [Source family](../formal/FrontierResearch/Lowering/TransportFamily.lean) · [Closed example](../formal/FrontierResearch/Lowering/TransportFamilyExample.lean)

## Independent transport audit

A separate reader checked the formal statements in clean source archives. At `6ae5a2e` the three changed Lean targets built in 52 jobs. All 36 infrastructure tests passed. The reader independently applied the arbitrary column map under a live kind variable and term assumption. They checked that the identity obstruction quantifies over every possible term at the computed arrow and that the same identity has a separate F₁ typing. Direct axiom queries on the obstruction, reindexing, substitution, and grouping found only `propext` and `Quot.sound`. The earlier 220-declaration inventory at that revision did not include these new theorems. [Group before elimination](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6ae5a2e) · [Identity, actual reader](../formal/FrontierResearch/Lowering/TransportRead.lean)

At `5fc4ebc` the reader also constructed two instances of `through_function`, one with an ordinary type parameter and one with a unary-constructor parameter. The independent probes used an open row and an explicit reader that declines every closed scheme. They confirmed that both judgments followed from source kinds. The arbitrary-computation lemmas `eliminate` and `regroup` still require a target declaration as a premise. The client theorems build that declaration themselves. [Single-carrier theorem](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/5fc4ebc)

## Independent open-family audit

A second reader built a clean archive of `a252c7a` and compiled the two readers, examples and independent probes in 53 jobs. They checked both directions of `recover_iff`. Their positive control contained a genuine redex depending on a live parameter: λY.(λZ.Z) X and λY.X give the same open input. Another presentation had duplicate and unused entries. They also checked the two capture rejections with other variables of the right kinds in scope. They read back `two_uses` and confirmed that it requires no target typing or supplied column list. Their direct axiom queries returned only `propext` and `Quot.sound`. [Reviewed code](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/a252c7a)

## Independent introduction and transport audit

A third reader built `SchemeIntro` and `TransportCertified` from a clean archive of `6118c49` in 51 jobs. They instantiated the F₁ theorem at depths 1, 2 and 3 and checked the exact raw trace index at depth 3. The closed term supplies both K and the identity carrier. They confirmed the completeness statement is for the declared normal/neutral arrow fragment, and checked the valid typings on the negative `needs_inner_instance` test. Their axiom queries found only `propext` and `Quot.sound`. [Reviewed proof](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/6118c49)

## Integration checks

The public entry point takes the raw source trace and proof that its context is well-kinded. Successful checking constructs the computed F₁ type of that same raw subject. Knowing the reader rejected a proof does not decide whether its raw term has a different F₁ typing. [Public checker](../formal/FrontierResearch/Lowering/TransportCertified.lean)

The following probe ran against the combined modules with `lake -d formal env lean /path/to/ReleaseProbe.lean`. The first guard executes normalization at an outer variable. It checks the exact single column after two different input spellings under another binder. The second guard executes a closed transport example. The last line checks the unbounded theorem.

```lean
import FrontierResearch.Lowering.TransportFamilyRead
import FrontierResearch.Lowering.TransportCertified

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering

private def aliasBody := Ty.all Finite.highKind (.all .star (.arr
  (.app (.var 1) (.abs .star (.app (.abs .star (.var 0)) (.var 3))))
  (.app (.var 1) (.abs .star (.var 3)))))

private theorem aliasKind : HasKind [.star] aliasBody .star :=
  .all (.all (.arr (.app (.var rfl) (.abs (.app (.abs (.var rfl)) (.var rfl))))
    (.app (.var rfl) (.abs (.var rfl)))))

#guard (TransportFamilyRead.recover aliasKind).map TransportFamilyRead.Family.inputs ==
  some [Ty.abs .star (.var 1)]
#guard TransportCertified.accepts (TransportCertified.completeTrace 2)

example (n : Nat) : F1.HasType [] [] (TransportCertified.completeTerm n) TransportExamples.result :=
  (TransportCertified.closed_at_every_depth n).2.2
```

The combined inventory adds 87 public declarations. Direct `#print axioms` on all 87 gave 74 using `propext` and `Quot.sound`, and 13 using only `propext`. The 36 infrastructure tests passed. The manifest has no experiments. [Axiom inventory](../formal/audit.json) · [Fresh-clone reproduction](../docs/reproduction.md)

Fresh-clone reproduction at [2e1105e](https://github.com/mhenglein/TLCA-12-typability-hierarchy/commit/2e1105e) passed on Python 3.12.5 and Lean 4.33.1. The inventory checked all 307 public declarations and the new Lean kernel process replayed the proof. The 36 infrastructure tests passed. Research experiments were `NOT_RUN` because zero are registered.
