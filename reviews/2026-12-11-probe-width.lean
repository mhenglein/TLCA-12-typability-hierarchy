import FrontierResearch.Lowering.ProbeTwoSlots

namespace ProbeWidthReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering ProbeTwoSlots ProbePadding ArrowPrefixes
open FreeHeadLowering (bottom)

private abbrev U := Rigid.unitTy
private abbrev un := Kind.arr .star .star
private abbrev bin := Kind.arr .star un
private abbrev tri := Kind.arr .star bin
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

-- More inputs to the single constructor do not give it two outputs.
theorem rejects : ¬ Fits [tri] [] [consumer] value := by
  intro h
  have small := (fits_iff.mp h).2
  simp at small

example {t} (h : HasType [] [consumer] value t) : ¬ Pair [tri] t t :=
  one_impossible inferInstance h

-- This higher kind takes a binary constructor as input.
theorem one_high :
    ¬ F1.FirstKind (.arr bin .star) ∧
      ∃ t, HasType [] [consumer] value t ∧ Pair [.arr bin .star] t t := higher

-- No proper type slots are needed among the two binders. The proof
-- checks the actual N (λy.k y) with z and k in separate slots.
theorem actual :
    ∃ a, Pair [bin,un] a U ∧
      F1.HasType [] [bottom,consumer] DomainProbe.subject (.arr a U) ∧
      F1.HasType [] [bottom,consumer] (Subject.rename Nat.succ value) a ∧
      F1.HasType [] [bottom,consumer]
        (.app DomainProbe.subject (Subject.rename Nat.succ value)) U :=
  application (r := [bin,un]) ⟨inferInstance,inferInstance,trivial⟩ (by decide) ku

-- Keep the very same lambda, but change k to accept just U → U.
-- This time no polymorphism at y is necessary.
private abbrev J := Ty.arr U U
theorem changed_receiver : Fits [] [] [.arr J U] value := by
  have kj : F1.HasKind [] J .star := .arr ku ku
  exact ⟨.arr J U, .lam kj (.app (.var rfl (.arr kj ku)) (.var rfl kj)),J,U,.refl,U,U,.refl⟩

example : ¬ ProbeMixed.Flexible ProbeWide.literal [bin] :=
  fun h => (by simpa using (flexible_iff.mp h).2)

example : ProbeMixed.Flexible ProbeWide.literal [bin,un] :=
  (flexible_iff (r := [bin,un])).mpr ⟨⟨inferInstance,inferInstance,trivial⟩,by decide⟩

#print axioms rejects
#print axioms one_high
#print axioms actual
#print axioms changed_receiver
#print axioms ProbeWidth.no_pair
#print axioms ProbeTwoSlots.flexible_iff
end ProbeWidthReview
