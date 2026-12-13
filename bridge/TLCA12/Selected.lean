import TLCA12.Atomic
import FrontierResearch.Lowering.LiveOnce

/-! Two old exact-type problems, with their original quantifiers. -/
namespace TLCA12.Selected
open FrontierResearch.Lowering

theorem splice : RelevantIdentity.Q056ExactAt := by
  intro s vs _ _ _ _ _ _ h
  exact Atomic.two h

theorem one : LiveOnce.One := LiveOnce.of_selected splice

theorem atThree : LiveOnce.OneAtThree := LiveOnce.to_three one

theorem atIdentity : RelevantIdentity.IdentityHeadAt := LiveOnce.identity_iff.mp one

end TLCA12.Selected
