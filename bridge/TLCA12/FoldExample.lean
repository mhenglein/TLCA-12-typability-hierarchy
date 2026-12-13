import TLCA12.FoldHierarchy
import TLCA12.ReturnExamples

/-! Neither of two individual loops can be traversed twice.
Alternating their two slots gives every positive threshold. -/
namespace TLCA12.Offset.Fold
open Network Scheme Return

def opposite : Diagram Unit Bool Bool where
  slots _ := [false,true]
  src _ := ()
  give x := [x]
  take x := [!x]

def both : Tour opposite where
  last := 1
  owner _ := ()
  port i := i != 0
  slot i := i
  atSlot i hi := by
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl|rfl <;> rfl
  link _ _ := rfl

private instance : DecidableRel allDep.dep := fun _ _ => isTrue trivial

theorem alternating : Twice allDep opposite.give opposite.take both.ports := by
  apply check_iff.mp
  decide

private theorem simple (p : Selection opposite) {es : List Bool} {x : Unit}
    (h : p.Segment es x) : es = [p.edge p.c.root] := by
  cases h with
  | start => rfl
  | next _ ne => exact False.elim (ne (Subsingleton.elim ..))

theorem no_simple : ¬ Feedback allDep opposite := by
  rintro ⟨p,es,lap,twice⟩
  rw [simple p lap] at twice
  have good := check_iff.mpr twice
  have fail (x : Bool) : check allDep opposite.give opposite.take [x] = false := by
    cases x <;> decide
  rw [fail] at good
  contradiction

theorem strict : ¬ Feedback allDep opposite ∧ ∀ j, ∃ t, Threshold allDep opposite j t :=
  ⟨no_simple,both.threshold alternating⟩

end TLCA12.Offset.Fold
