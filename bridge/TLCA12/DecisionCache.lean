import TLCA12.DecisionSeed

/-! Build a fresh finite table before the next sweep. Stop early
if the complete table has stabilized. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

abbrev Rows (V A : Type) := List (V × V × A)

def tab {A : Type} (vs : List V) (f : V → V → A) : Rows V A :=
  (grid vs).map fun z => (z.1,z.2,f z.1 z.2)

namespace Input
variable [DecidableEq V] {D : Input V}

def rounds (D : Input V) : Nat → Rows V Tag → Rows V Tag
  | 0, a => a
  | n+1, a =>
    let b := tab D.vertices (D.round (lookup .absent a))
    if a = b then a else D.rounds n b

def saved (D : Input V) := D.rounds (2 * (grid D.vertices).length) []

theorem rounds_eq (fin : D.Full) (n : Nat) {a : Rows V Tag} {i : Nat}
    (e : lookup .absent a = run D.round i) :
    lookup .absent (D.rounds n a) = run D.round (i+n) := by
  induction n generalizing i a with
  | zero => exact e
  | succ n ih =>
    have t : lookup .absent (tab D.vertices (D.round (lookup .absent a))) =
        run D.round (i+1) := by
      rw [e,run]
      exact store.eq fin _ _
    rw [rounds]
    split
    · rename_i h
      have st : lookup .absent a = run D.round (i+1) := by rw [← t,← h]
      clear ih
      rw [Nat.add_succ,run]
      suffices lookup .absent a = run D.round (i+n) from by
        rw [← this]
        exact st.trans (congrArg D.round e.symm)
      induction n with
      | zero => exact e
      | succ n nh => rw [Nat.add_succ,run,← nh];exact st.trans (congrArg D.round e.symm)
    · rw [show i+n.succ = i+1+n by omega]
      exact ih t

theorem saved_eq (fin : D.Full) :
    lookup .absent D.saved = D.links := by
  simpa only [saved,Nat.zero_add,links] using
    rounds_eq fin (2 * (grid D.vertices).length) (i := 0) (a := []) rfl

end Input
end TLCA12.Offset.Pattern.Decision
