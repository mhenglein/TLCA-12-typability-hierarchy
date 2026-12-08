import FrontierResearch.Lowering.FiniteCore

namespace FrontierResearch
namespace Lowering
namespace Finite

open Problem5
open Problem5.Omega
open Problem5.F1

def unaryIdentity : Ty := .abs .star (.var 0)

def properIdentity : Ty := .all .star (.arr (.var 0) (.var 0))

theorem omega_unaryIdentity (d : List Kind) :
    Omega.HasKind d unaryIdentity unaryKind := by
  apply Omega.HasKind.abs
  exact Omega.HasKind.var (by rfl)

theorem first_unaryIdentity (d : List Kind) :
    F1.HasKind d unaryIdentity unaryKind := by
  apply F1.HasKind.abs
  exact F1.HasKind.var (by rfl)

theorem omega_properIdentity (d : List Kind) :
    Omega.HasKind d properIdentity .star := by
  exact Omega.HasKind.all (.arr (.var rfl) (.var rfl))

theorem first_properIdentity (d : List Kind) :
    F1.HasKind d properIdentity .star := by
  exact F1.HasKind.all (.arr (.var rfl) (.var rfl))

theorem unaryIdentity_closed (s : Nat → Ty) :
    Ty.subst s unaryIdentity = unaryIdentity := by
  rfl

theorem properIdentity_closed (s : Nat → Ty) :
    Ty.subst s properIdentity = properIdentity := by
  rfl

def singletonSlot : List Ty := [unaryIdentity]

def slotZero : Fin singletonSlot.length := ⟨0, by decide⟩

theorem singleton_slot_eq (i : Fin singletonSlot.length) : i = slotZero := by
  apply Fin.ext
  apply Nat.lt_one_iff.mp
  simpa [singletonSlot] using i.isLt

theorem omega_singletonSlots : OmegaSlotFamily singletonSlot := by
  intro d i
  rw [singleton_slot_eq i]
  simpa [singletonSlot, slotZero] using omega_unaryIdentity d

theorem first_singletonSlots : FirstSlotFamily singletonSlot := by
  intro d i
  rw [singleton_slot_eq i]
  simpa [singletonSlot, slotZero] using first_unaryIdentity d

theorem closed_singletonSlots : ClosedSlotFamily singletonSlot := by
  intro s i
  rw [singleton_slot_eq i]
  simpa [singletonSlot, slotZero] using unaryIdentity_closed s

theorem finite_singletonSlots : FiniteSlotFamily singletonSlot :=
  ⟨omega_singletonSlots, first_singletonSlots, closed_singletonSlots⟩

def applyTerm : Term := .lam (.lam (.app (.var 1) (.var 0)))

def applySlot : SlotExpr singletonSlot := .slot slotZero

def applyFun : SlotExpr singletonSlot := .arr applySlot applySlot

theorem applySkeleton :
    SlotTyping singletonSlot [] applyTerm (.arr applyFun applyFun) := by
  apply SlotTyping.lam
  apply SlotTyping.lam
  apply SlotTyping.app
  · exact SlotTyping.var (a := applyFun) (by rfl)
  · exact SlotTyping.var (a := applySlot) (by rfl)

/-- The same raw application-bearing subject is high-typable before lowering. -/
theorem applyOmegaHigh :
    Omega.HasType [] [] applyTerm
      (.all highKind
        (.arr
          (.arr
            (.app (.var 0) unaryIdentity)
            (.app (.var 0) unaryIdentity))
          (.arr
            (.app (.var 0) unaryIdentity)
            (.app (.var 0) unaryIdentity)))) := by
  simpa [applyTerm, applyFun, applySlot, slotZero, singletonSlot, SlotExpr.omega] using
    (omega_slotTyping_high_gen omega_singletonSlots applySkeleton)

/-- The same subject has a closed F₁ typing with one ordinary quantifier. -/
theorem applyFirst :
    F1.HasType [] [] applyTerm
      (.all .star
        (.arr
          (.arr (.var 0) (.var 0))
          (.arr (.var 0) (.var 0)))) := by
  simpa [applyTerm, applyFun, applySlot, slotZero, singletonSlot, SlotExpr.first, closeSlots] using
    (first_slotTyping_closed first_singletonSlots applySkeleton)

theorem applySameTerm :
    Omega.HasType [] [] applyTerm
        (.all highKind
          (.arr
            (.arr
              (.app (.var 0) unaryIdentity)
              (.app (.var 0) unaryIdentity))
            (.arr
              (.app (.var 0) unaryIdentity)
              (.app (.var 0) unaryIdentity)))) ∧
      F1.HasType [] [] applyTerm
        (.all .star
          (.arr
            (.arr (.var 0) (.var 0))
            (.arr (.var 0) (.var 0)))) := by
  simpa [applyTerm, applyFun, applySlot, slotZero, singletonSlot,
    SlotExpr.omega, SlotExpr.first, closeSlots] using
    (sameTermFiniteSpecialization finite_singletonSlots applySkeleton)

/-- A concrete high `gen`/`inst`/β-conversion component using the same closed
unary slot and a closed proper base. -/
theorem identityOmegaComponent :
    Omega.HasType [] [] Term.identity
      (.arr (component unaryIdentity properIdentity)
        (component unaryIdentity properIdentity)) := by
  simpa [singletonSlot, slotZero] using
    (omega_identity_high_component singletonSlot omega_singletonSlots
      closed_singletonSlots properIdentity omega_properIdentity properIdentity_closed
      slotZero)

end Finite
end Lowering
end FrontierResearch
