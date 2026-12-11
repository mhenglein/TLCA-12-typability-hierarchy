import FrontierResearch.Lowering.NormalHead

namespace ParallelNormalReview
open FrontierResearch.Lowering FrontierResearch.Problem5
open Subject SingleRedex NormalHead

private abbrev nestedSource : Term :=
  .lam (.app (.lam (.app (.var 0) (.var 0)))
    (.app (.lam (.var 0)) (.var 0)))
private abbrev nestedTarget : Term := .lam (.app (.var 0) (.var 0))

theorem nested_duplication_develops : Develop nestedSource nestedTarget := by
  have inner : Develop
      (.app (.lam (.app (.var 0) (.var 0)))
        (.app (.lam (.var 0)) (.var 0)))
      (inst (.app (.var 0) (.var 0)) (.var 0)) := by
    apply Develop.beta
    · exact .app (.var 0) (.var 0)
    · exact .beta (.var 0) (.var 0) (by decide)
    · decide
  simpa [nestedSource, nestedTarget, inst, subst, one] using Develop.lam inner

theorem nested_duplication_typable : F1.Typable nestedSource :=
  develop_to_normal_typable nested_duplication_develops (by decide)

theorem nested_completeNormal :
    normalDevelopment nestedSource = some nestedTarget := by decide

private abbrev freshRedex : Term :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0))

private abbrev erasedControl : Term :=
  .app (.lam (.lam (.var 0))) (.lam (.var 0))

theorem fresh_redex_rejected : normalDevelopment freshRedex = none := by decide

theorem erased_control_rejected : completeDevelopment erasedControl = none := by decide

private theorem no_step_var (z : Term) : ¬ Step (.var 0) z := by
  intro step
  cases step

private theorem no_step_dup (z : Term) :
    ¬ Step (.app (.var 0) (.var 0)) z := by
  intro step
  cases step
  · exact no_step_var _ ‹_›
  · exact no_step_var _ ‹_›

theorem nested_no_one_step_normal {z : Term} (step : Step nestedSource z) :
    redexes z ≠ 0 := by
  intro normal
  change Step
    (.lam (.app (.lam (.app (.var 0) (.var 0)))
      (.app (.lam (.var 0)) (.var 0)))) z at step
  cases step with
  | lam inner =>
    change Step
      (.app (.lam (.app (.var 0) (.var 0)))
        (.app (.lam (.var 0)) (.var 0))) _ at inner
    cases inner with
    | beta b u => revert normal; decide
    | left inner =>
      cases inner with
      | lam inner => exact (no_step_dup _ inner).elim
    | right inner =>
      cases inner with
      | beta b u => revert normal; decide
      | left inner =>
        cases inner with
        | lam inner => exact (no_step_var _ inner).elim
      | right inner => exact (no_step_var _ inner).elim

end ParallelNormalReview
