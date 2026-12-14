import TLCA12.DecisionPriceBound

/-! Both budgets for every ordered pair, including negative and
positive unboundedness. This endpoint makes no typing assumptions. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

def Report.side (R : Report V) (b : Bool) := if b then R.lo else R.hi

namespace Input
variable [DecidableEq V] {D : Input V}

theorem side_eq (fin : D.Full) (b : Bool) :
    D.report.side b = D.limits b D.links := by
  cases b <;> simp [Report.side,report,saved_eq fin]

theorem thresholds (fin : D.Full) (b : Bool) (x y : V) (a : Int) :
    (D.report.side b x y).allows a ↔
      ∃ k, D.graph.Down x k y ∧ (if b then k else -k) ≤ a := by
  rw [side_eq fin]
  exact allWalks fin b x y a

theorem magnitude (fin : D.Full) {b : Bool} (h : D.report.side b x y = .fixed i) :
    i.natAbs ≤ 2^(2 * D.vertices.length^2 + 1 + D.vertices.length) := by
  have g := limitBound fin b x y
  rw [← side_eq fin b,h] at g
  exact g

theorem minimum (fin : D.Full) {b : Bool} (h : D.report.side b x y = .fixed i) :
    (∃ k, D.graph.Down x k y ∧ weight b k = i) ∧
      ∀ k, D.graph.Down x k y → i ≤ weight b k := by
  have q : Best b (fun k => D.graph.Down x k y) (.fixed i) := by
    rw [← h,side_eq fin]
    exact allWalks fin b x y
  have lower : ∀ k, D.graph.Down x k y → i ≤ weight b k := fun k d =>
    (q _).mpr ⟨k,d,Int.le_refl _⟩
  obtain ⟨k,d,w⟩ := (q i).mp (Int.le_refl _)
  exact ⟨⟨k,d,Int.le_antisymm w (lower k d)⟩,lower⟩

end Input
end TLCA12.Offset.Pattern.Decision
