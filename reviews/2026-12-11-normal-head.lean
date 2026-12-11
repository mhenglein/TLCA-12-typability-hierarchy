import FrontierResearch.Lowering.NormalHead

/-! Positive duplication, an open trailing call, and an erased divergent operand. -/
namespace NormalHeadReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open SingleRedex FixedOperator CriticalDemands NormalHead Subject

private abbrev bot := FreeHeadLowering.bottom
private abbrev I := Term.identity
private abbrev duplicateInto (k x : Nat) : Term := .app (.app (.var k) (.var x)) (.var x)
private abbrev D := Term.selfApp

-- The closed result is λk.k D D. D itself duplicates its parameter.
example : F1.HasType [] [] (.app (.lam (.lam (duplicateInto 0 1))) D) (.arr bot bot) := by
  apply positive (b := .lam (duplicateInto 0 1)) (u := D) (vs := []) (n := 0) <;> decide

-- The final program is open and still includes its trailing argument.
example : F1.HasType [] [bot] (Splice.apps (.app (.lam (duplicateInto 1 0)) I) [D]) bot := by
  apply positive (b := duplicateInto 1 0) (u := I) (vs := [D]) (n := 1) <;> decide

-- The operand has two free term variables, including an applied head.
example : F1.HasType [] (context 2)
    (.app (.lam (.lam (duplicateInto 0 1))) (.app (.var 1) (.var 0))) (.arr bot bot) := by
  apply positive (b := .lam (duplicateInto 0 1)) (u := .app (.var 1) (.var 0)) (vs := []) (n := 2) <;> decide

-- Erasing a divergent operand can leave the identity in one head step.
example : ¬ F1.Typable (.app (.lam I) (.app D D)) := by
  intro h
  exact HeadNormalization.loop_not_typable
    ((typable_iff (b := I) (u := .app D D) (vs := []) rfl).mp h)

-- The first head contraction of self-application creates I I, which is still a redex.
example : redexes (inst (.app (.var 0) (.var 0)) I) = 1 := rfl

end NormalHeadReview
