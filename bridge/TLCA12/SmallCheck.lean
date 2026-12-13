import TLCA12.MinBoundEight
import TLCA12.Small
import TLCA12.SmallIdentity

/-! Closed normal endomorphisms, with each syntax node of unit cost. -/
namespace TLCA12.Small
open FomegaCollapse

/-- Separate order zero from some finite order. -/
def Separates (t : Tm) :=
  t.Below 0 ∧ t.Normal ∧ (∃ r, EndAt r t) ∧ ¬ EndAt 0 t

theorem lower {t : Tm} (h : Separates t) : 8 ≤ t.nodes := by
  obtain ⟨closed,normal,⟨_,hi⟩,no⟩ := h
  exact Nat.le_of_not_gt fun lt => no (MinBoundEight.low_lt_eight closed normal lt hi)

/-- The upper witness already has an order-one endomorphism typing. -/
theorem upper : ∃ t : Tm, Separates t ∧ EndAt 1 t ∧ t.nodes = 13 := by
  exact ⟨Identity.witness, ⟨Identity.closed,Identity.normal,
    ⟨1,Identity.positive⟩,Identity.negative⟩, Identity.positive,Identity.nodes⟩

/-- A smaller normal separator, if one exists, has size in [8,12]. -/
theorem remaining {t : Tm} (h : Separates t) (short : t.nodes < Identity.witness.nodes) :
    8 ≤ t.nodes ∧ t.nodes ≤ 12 := by
  rw [Identity.nodes] at short
  exact ⟨lower h,Nat.le_of_lt_succ short⟩

end TLCA12.Small
