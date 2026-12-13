import TLCA12.Atomic
import FrontierResearch.Lowering.LiveOnce

/-! Two old exact-type problems, with their original quantifiers. -/
namespace TLCA12.Selected
open FrontierResearch.Lowering

open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open ObserverVariable (W)

/-- One saturated call, even with erasing, unreduced arguments. -/
theorem saturated {s t : Term} {vs : List Term} (sc : Splice.Scoped s t vs)
    (h : HasType [] [] (Splice.operator s t vs) (.arr W W)) :
    F1.HasType [] [] (Splice.operator s t vs) (.arr W W) := by
  obtain ⟨sel,_,other⟩ := (SpliceOmega.omega_iff sc).mp h
  exact (SpliceFirst.first_iff sc).mpr
    ⟨Atomic.two sel,Atomic.context [0,1] (by simp [Splice.D]) other⟩

theorem projection :
    F1.HasType [] [] (Splice.operator (.var 1) (.var 0) []) (.arr W W) :=
  saturated (by simp [Splice.Scoped,SingleRedex.freeWidth]) SpliceOmega.positive_control

theorem splice : RelevantIdentity.Q056ExactAt := by
  intro s vs _ _ _ _ _ _ h
  exact Atomic.two h

theorem one : LiveOnce.One := LiveOnce.of_selected splice

theorem atThree : LiveOnce.OneAtThree := LiveOnce.to_three one

theorem atIdentity : RelevantIdentity.IdentityHeadAt := LiveOnce.identity_iff.mp one

end TLCA12.Selected
