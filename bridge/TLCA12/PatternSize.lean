import TLCA12.PatternRepeat

/-! All solvable single comparisons using fewer than four arrows
in total have a solution in System F. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

def count : Form X → Nat
  | .hole _ => 0
  | .arr u v => count u + count v + 1

namespace Small

theorem leaf (h : count a = 0) : ∃ x, a = .hole x := by
  cases a with
  | hole x => exact ⟨x,rfl⟩
  | arr a b => rw [count] at h; omega

theorem two (h : count a = 1) : ∃ x y, a = .arr (.hole x) (.hole y) := by
  cases a with
  | hole x => rw [count] at h; omega
  | arr a b =>
    rw [count] at h
    obtain ⟨x,rfl⟩ := leaf (a := a) (by omega)
    obtain ⟨y,rfl⟩ := leaf (a := b) (by omega)
    exact ⟨x,y,rfl⟩

theorem little (m : count a ≤ 2) (n : count b ≤ 1) (h : Solvable [(a,b)] r) :
    Solvable [(a,b)] 0 := by
  by_cases q : count b = 0
  · obtain ⟨x,rfl⟩ := leaf q
    exact hole _ _ _
  obtain ⟨u,v,rfl⟩ := two (a := b) (by omega)
  cases a with
  | hole x => exact flip (hole _ _ _)
  | arr a b =>
    rw [count] at m
    by_cases k : count a = 1
    · obtain ⟨x,y,rfl⟩ := two k
      obtain ⟨z,rfl⟩ := leaf (a := b) (by omega)
      exact triple h
    obtain ⟨x,rfl⟩ := leaf (a := a) (by omega)
    by_cases j : count b = 1
    · obtain ⟨y,z,rfl⟩ := two j
      exact swap (triple (swap h))
    obtain ⟨y,rfl⟩ := leaf (a := b) (by omega)
    exact leaves _ _ _ _

end Small

theorem lower (m : count a + count b < 4) (h : Test a b r) : Test a b 0 := by
  have q := test.mp h
  apply literal
  by_cases e : count a = 0
  · obtain ⟨x,rfl⟩ := Small.leaf e
    exact flip (hole _ _ _)
  by_cases f : count b = 0
  · obtain ⟨x,rfl⟩ := Small.leaf f
    exact hole _ _ _
  by_cases d : count b ≤ 1
  · exact Small.little (by omega) d q
  · exact flip (Small.little (by omega) (by omega) (flip q))

end Pairs
end TLCA12.Offset.Pattern
