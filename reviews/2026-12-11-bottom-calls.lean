import FrontierResearch.Lowering.ParallelIdentity
import FrontierResearch.Lowering.BottomCounterexample

namespace BottomCallsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject BottomCalls CallDichotomy BottomCounterexample
open FreeHeadLowering

private abbrev p := Ty.arr bottom bottom
private theorem kb : F1.HasKind [] bottom .star := .all (.var rfl)
private theorem kp : F1.HasKind [] p .star := .arr kb kb

example : Test p ∧ ¬ Fresh p :=
  ⟨(test_iff kp).mpr passes,fun fresh => no_all_calls (at_bot (g := []))
    (by simp [SubjectPreservation.WellFormed]) ((fresh_iff kp).mp fresh)⟩

-- x ((λw.z) x) uses the same closed G both as a function and as a value.
private abbrev body : Term := .app (.var 0) (.app (.lam (.var 2)) (.var 0))
private theorem source : F1.HasType [] [p,bottom] body U := by
  have x : F1.HasType [] [p,bottom] (.var 0) p := .var rfl kp
  have z : F1.HasType [] [p,p,bottom] (.var 2) bottom := .var rfl kb
  exact .inst (.app x (.app (.lam kp z) x)) (.all (.arr (.var rfl) (.var rfl)))

theorem both_uses : F1.HasType [] [bottom] (.app (.lam body) guard) bottom :=
  ParallelIdentity.from_body (i := 0) (by decide) source kp (by simpa [SubjectPreservation.WellFormed] using kb)
    (.var rfl kb) at_bot (.var rfl kp) passes kb

-- A different body really needs G at U → U. It cannot retain that
-- request while also passing the bottom test.
example (typed : F1.HasType [] [] guard t) (old : CriticalDemands.Serves t (.arr U U)) :
    ¬ Test t :=
  incompatible typed (by simp [SubjectPreservation.WellFormed]) old

#print axioms both_uses
end BottomCallsReview
