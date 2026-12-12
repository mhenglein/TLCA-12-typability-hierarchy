import TLCA12.Controls
import FrontierResearch.Lowering.LiveThree
import FrontierResearch.Lowering.LiveTwin
import FrontierResearch.Lowering.ProbeTwoSlots

/-! These results use the older reductions. None is needed to prove collapse. -/
namespace TLCA12.Consequences
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering

theorem original : LiveCollapse.Collapse := TLCA12.collapse

theorem noCritical (m : Term) : ¬ CriticalHead.Critical m :=
  fun h => h.fails (original m h.source)

/-- The two typings sought in #224. Both have empty contexts. -/
theorem pair : ∀ l, LiveCollapse.Shape l → HasType [] [] l LiveCollapse.V →
    LiveCollapse.HasPair l :=
  LiveCollapse.shape_iff.mp original

theorem last : ∀ v, LiveLast.Test v → F1.Typable (LiveComponents.spine v LiveLast.I) :=
  LiveLast.collapse_iff.mp original

/-- Exactness follows here from the special canonical test, not from
a general rule preserving the source type. -/
theorem canonical : ∀ {u a}, HasType [] [] u a →
    F1.HasType [] [] (LiveTwin.test (FixedOperator.canonical u)) LiveCollapse.D :=
  LiveTwin.exact_iff.mp original

/-- Feed a genuinely higher-order open derivation from #4 through the proof.
The consumer has one slot. Its replacement need not have the old type. -/
theorem twoProjections : ∃ g b, List.length g = 1 ∧ (∀ t ∈ g, F1.HasKind [.star] t .star) ∧
    F1.HasType [.star] g ProbeTwoSlots.value b := by
  obtain ⟨_, h, _⟩ := ProbeTwoSlots.higher.2
  apply lower _ h
  intro t ht
  simp only [List.mem_singleton] at ht
  subst t
  exact .arr (.all (.all (.arr (.var rfl) (.var rfl)))) (.all (.arr (.var rfl) (.var rfl)))

end TLCA12.Consequences
