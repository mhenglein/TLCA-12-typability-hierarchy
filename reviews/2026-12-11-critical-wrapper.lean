import FrontierResearch.Lowering.CriticalHead

namespace FrontierResearch.Lowering.ReviewBinaryWrapper
open Problem5 Problem5.Omega ObserverVariable TwoUseTest

private abbrev U := Rigid.unitTy
private theorem ku : F1.HasKind d U .star := F1.Boundary.typing_is_proper (IdentityOperator.id_first d [])
private theorem kw : F1.HasKind d W .star := F1.Boundary.typing_is_proper (IdentityOperator.k_first d [])

/-- The original operator is a free variable. All use counts retain the exact
result both before and after an implicit instantiation at a new type. -/
theorem open_operator (n : Nat) :
    F1.HasType [] [.arr W U] (test n (.var 0)) U ∧
      F1.HasType [] [.arr W U] (test n (.var 0)) (.arr W W) := by
  have kp : F1.HasKind [] (.arr W U) .star := .arr kw ku
  have ctx : SubjectPreservation.WellFormed [] [.arr W U] := by
    intro a ha
    exact (List.mem_singleton.mp ha) ▸ kp
  have call : F1.HasType [] [.arr W U] (.app (.var 0) K) U :=
    .app (.var rfl kp) (IdentityOperator.k_first [] _)
  exact ⟨(exact_test_iff n ctx).mpr call, (exact_test_iff n ctx).mpr (.inst call kw)⟩

/-- The actual two-use root with a closed operator is inhabited. -/
theorem exactly_two :
    FixedOperator.occurrences 0 (body 1 Term.identity) = 2 ∧
      F1.HasType [] [] (test 1 Term.identity) W ∧
      ¬ CriticalHead.Critical (test 1 Term.identity) := by
  have exposed : F1.HasType [] [] (.app Term.identity K) W :=
    .app (.inst (IdentityOperator.id_first [] []) kw) (IdentityOperator.k_first [] [])
  exact ⟨by decide, (exact_test_iff 1 (by intro t ht; cases ht)).mpr exposed,
    CriticalHead.fixed_test_never_critical _ _⟩

#print axioms TwoUseTest.exact_test_iff
#print axioms CriticalHead.fixed_test_never_critical

end FrontierResearch.Lowering.ReviewBinaryWrapper
