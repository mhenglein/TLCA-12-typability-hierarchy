import FrontierResearch.Lowering.ProbeLiveWidths

namespace LivePowersReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering ProbeLivePowers ProbeLiveTwice ProbeLiveWidths
open F1.Q010 (iterTy liftAt prepend)
open Rigid (unary high)
open UniformArrowOperand (scheme)
private abbrev binary := Kind.arr .star unary
private theorem kd : F1.HasKind [] double unary := .abs (.arr (.var rfl) (.var rfl))
private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem step (x : Ty) : ∃ a, Conv (.app double x) (.arr a x) := ⟨x,.beta⟩

-- Contradictory requirements use two inhabited requests.
example : F1.HasType [] [] Term.identity U := IdentityOperator.id_first _ _
example : F1.HasType [] [] (.lam Term.identity) (returns U) := by
  exact .gen (.lam (.var rfl) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))

theorem fixed : ¬ AtWidth binary U (returns U) := by
  rintro ⟨_,shape,h⟩
  exact impossible inferInstance ku shape h
example : AtWidth high U (returns U) := constant_pair ku
example : ProbePadding.Fits [] [] [] twice := free

-- Only the receiver is fixed. The input may depend on the outer binder.
theorem mixed : AtWidth high (liftAt double 2) (liftAt double 5) ∧
    (¬ AtWidth binary (liftAt double 2) (liftAt double 5)) ∧
    Accept [binary,unary] (liftAt double 2) (liftAt double 5) :=
  ⟨higher_pair kd 2 5,
    fun h => (by decide : 2 ≠ 5) ((double_iff inferInstance 2 5).mp h),
    (minimum (r := [binary,unary]) kd step 2 5 ⟨inferInstance,inferInstance,trivial⟩).mpr (by decide)⟩

example : ¬ AtWidth unary (liftAt prepend 0) (liftAt prepend 4) :=
  fun h => (by decide : 0 ≠ 4) ((prepend_iff inferInstance 0 4).mp h)
example : ¬ Accept [] (liftAt double 0) (liftAt double 0) :=
  fun h => (by decide : ¬ (if 0 = 0 then 1 else 2 : Nat) ≤ ([] : List Kind).length)
    ((minimum (r := []) kd step 0 0 trivial).mp h)
example : Accept [binary] (liftAt double 5) (liftAt double 5) :=
  (minimum (r := [binary]) kd step 5 5 ⟨inferInstance,trivial⟩).mpr (by decide)

-- Counts are not the invariant for every constructor. Here two
-- different constructors and different counts yield the same output.
theorem same : Accept [.star] (liftAt double 0) (liftAt identity 2) := by
  have ki : F1.HasKind [] identity unary := .abs (.var rfl)
  apply (powers (r := [.star]) kd ki 0 2 ⟨inferInstance,trivial⟩).mpr
  exact ⟨by decide,.inr (.sym (Conv.trans .beta .beta))⟩

theorem lookup (n : Nat) :
    HasType [] [packed double] (.var 0) (liftAt double n) ∧
    F1.HasType [] [scheme] (.var 0) (liftAt double n) := ⟨higher kd n,lower kd n⟩

example : F1.HasType [] [] twice (.all .star (.all .star
    (.arr scheme (result (liftAt double 2) (liftAt double 5))))) := first_pair kd 2 5

#print axioms fixed
#print axioms mixed
#print axioms same
#print axioms lookup
#print axioms ProbeLiveWidths.criterion
#print axioms ProbeLiveWidths.minimum
end LivePowersReview
