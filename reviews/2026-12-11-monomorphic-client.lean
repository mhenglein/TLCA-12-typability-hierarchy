import FrontierResearch.Lowering.MonomorphicRigidity
import FrontierResearch.Lowering.MonomorphicObserver

open FrontierResearch Problem5 Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.FiniteClients

#check MonomorphicRigidity.constant_or_injective
#check MonomorphicRigidity.collision_forces_constant
#check MonomorphicExpansion.observed
#check MonomorphicExpansion.constant_of_unused
#check MonomorphicPoint.closed_arrow_observation_iff_kind
#check MonomorphicObservation.forallFree_closed_arrow
#check MonomorphicObserver.compatible

#print axioms FrontierResearch.Lowering.MonomorphicRigidity.constant_or_injective
#print axioms FrontierResearch.Lowering.MonomorphicRigidity.collision_forces_constant
#print axioms FrontierResearch.Lowering.MonomorphicPoint.fillAt_equal_mass
#print axioms FrontierResearch.Lowering.MonomorphicExpansion.constant_of_unused

namespace AuditClient
open FrontierResearch.Lowering.MonomorphicObservation
open FrontierResearch.Lowering.MonomorphicRigidity

def I : Ty := .abs .star (.var 0)
def D : Ty := .abs .star (.arr (.var 0) (.var 0))
def Ired : Ty := .abs .star (.app (.abs .star (.var 0)) (.var 0))
def dup : Ty := .abs .star (.arr (.var 0) (.var 0))
def Lbody : Ty := .arr (.var 0) (.arr (.var 0) (.var 0))
def Rbody : Ty := .arr (.arr (.var 0) (.var 0)) (.var 0)
def L : Ty := .abs .star Lbody
def R : Ty := .abs .star Rbody

example : HasKind [] I Rigid.unary := by
  exact .abs (.var rfl)
example : HasKind [] D Rigid.unary := by
  exact .abs (.arr (.var rfl) (.var rfl))
example : HasKind [] Ired Rigid.unary := by
  exact .abs (.app (.abs (.var rfl)) (.var rfl))
example : ForallFree Ired := by simp [Ired, MonomorphicObservation.ForallFree]
example : Conv Ired I := by
  unfold Ired I
  exact .abs .beta
example : MonomorphicObservation.ClosedArrowConstructor Ired :=
  MonomorphicObservation.forallFree_closed_arrow
    (by exact .abs (.app (.abs (.var rfl)) (.var rfl)))
    (by simp [Ired, MonomorphicObservation.ForallFree])

example : HasKind [] L Rigid.unary := by
  exact .abs (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))
example : HasKind [] R Rigid.unary := by
  exact .abs (.arr (.arr (.var rfl) (.var rfl)) (.var rfl))
example : MonomorphicObservation.ClosedArrowConstructor L :=
  MonomorphicObservation.forallFree_closed_arrow
    (by exact .abs (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))
    (by simp [L, Lbody, MonomorphicObservation.ForallFree])
example : MonomorphicObservation.ClosedArrowConstructor R :=
  MonomorphicObservation.forallFree_closed_arrow
    (by exact .abs (.arr (.arr (.var rfl) (.var rfl)) (.var rfl)))
    (by simp [R, Rbody, MonomorphicObservation.ForallFree])
example : MonomorphicPoint.mass Lbody = MonomorphicPoint.mass Rbody := by
  rfl
private theorem LR_not_conv : ¬ Conv L R := by
  intro h
  obtain ⟨z, l, r⟩ := ConversionCore.convJoin h
  have hl := ConversionNormal.normalStarEq
    (ConversionNormal.BetaNormal.abs
      (ConversionNormal.BetaNormal.arr .var (.arr .var .var))) l
  have hr := ConversionNormal.normalStarEq
    (ConversionNormal.BetaNormal.abs
      (ConversionNormal.BetaNormal.arr (.arr .var .var) .var)) r
  have ne : L ≠ R := by simp [L, R, Lbody, Rbody]
  exact ne (hl.symm.trans hr)
example : ¬ Conv (L.app Rigid.unitTy) (R.app Rigid.unitTy) := by
  intro h
  have source : Conv L R :=
    (MonomorphicPoint.closed_arrow_observation_iff_kind
      (MonomorphicObservation.forallFree_closed_arrow
        (by exact .abs (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))
        (by simp [L, Lbody, MonomorphicObservation.ForallFree]))
      (MonomorphicObservation.forallFree_closed_arrow
        (by exact .abs (.arr (.arr (.var rfl) (.var rfl)) (.var rfl)))
        (by simp [R, Rbody, MonomorphicObservation.ForallFree]))
      (d := []) (s := Rigid.unitTy)
      (by exact .all (.arr (.var rfl) (.var rfl)))).mp h
  exact LR_not_conv source

def Huses : Ty := .abs Rigid.unary (.app (.var 0) Rigid.unitTy)
def Hconstant : Ty := .abs Rigid.unary Rigid.unitTy
def Hnested : Ty :=
  .abs Rigid.unary
    (.all .star (.app (.var 1) Rigid.unitTy))

private theorem hconstant_at (x : Ty) :
    Conv (.app Hconstant x) Rigid.unitTy := by
  unfold Hconstant
  have h : Conv (.app (.abs Rigid.unary Rigid.unitTy) x)
      (instantiate Rigid.unitTy x) := .beta
  change Conv _ (Rigid.unitTy.subst (oneSub x)) at h
  rw [Shared.closed_omega_sub (by exact .all (.arr (.var rfl) (.var rfl)))] at h
  exact h

private theorem huses_I :
    Conv (.app Huses I) Rigid.unitTy := by
  unfold Huses I
  exact Conv.trans Conv.beta Conv.beta

private theorem huses_D :
    Conv (.app Huses D) (Ty.arr Rigid.unitTy Rigid.unitTy) := by
  unfold Huses D
  exact Conv.trans Conv.beta Conv.beta

example : ¬ Conv (.app Huses I) (.app Huses D) := by
  intro collision
  exact (UnaryProbe.arrow_ne_all
    (Conv.trans (Conv.sym huses_D)
      (Conv.trans (Conv.sym collision) huses_I))).elim

example : HasKind [] Huses Rigid.high := by
  exact .abs (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl))))
example : HasKind [] Hconstant Rigid.high := by
  exact .abs (.all (.arr (.var rfl) (.var rfl)))
example : HasKind [] Hnested Rigid.high := by
  exact .abs (.all (.app (.var (i := 1) rfl) (.all (.arr (.var rfl) (.var rfl)))))

example : (∀ x y, Conv (.app Hconstant x) (.app Hconstant y)) ∨
    (∀ {f g}, MonomorphicObservation.ClosedArrowConstructor f →
      MonomorphicObservation.ClosedArrowConstructor g →
      (Conv (.app Hconstant f) (.app Hconstant g) ↔ Conv f g)) :=
  MonomorphicRigidity.constant_or_injective
    (h := Hconstant) (ctx := [])
    (by exact .abs (.all (.arr (.var rfl) (.var rfl))))

example : Conv (.app Hconstant Hnested) (.app Hconstant
    (.all Rigid.high (.arr (.var 0) (.var 0)))) :=
  (hconstant_at Hnested).trans (hconstant_at
    (.all Rigid.high (.arr (.var 0) (.var 0)))).sym

example : (∀ x y, Conv (.app Huses x) (.app Huses y)) ∨
    (∀ {f g}, MonomorphicObservation.ClosedArrowConstructor f →
      MonomorphicObservation.ClosedArrowConstructor g →
      (Conv (.app Huses f) (.app Huses g) ↔ Conv f g)) :=
  MonomorphicRigidity.constant_or_injective
    (h := Huses) (ctx := [])
    (by exact .abs (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl)))))

def Hvar : Ty := .var 0
example : HasKind [Rigid.high] Hvar Rigid.high := by
  exact .var rfl
example : (∀ x y, Conv (.app Hvar x) (.app Hvar y)) ∨
    (∀ {f g}, MonomorphicObservation.ClosedArrowConstructor f →
      MonomorphicObservation.ClosedArrowConstructor g →
      (Conv (.app Hvar f) (.app Hvar g) ↔ Conv f g)) :=
  MonomorphicRigidity.constant_or_injective
    (ctx := [Rigid.high]) (h := Hvar) (by exact .var rfl)

example : ¬ Conv I D := MonomorphicObservation.asymmetric_not_convertible

example :
    Conv (Ired.app (.var 0)) (D.app (.var 0)) ↔ Conv Ired D :=
  MonomorphicPoint.closed_arrow_observation_iff_kind
    (MonomorphicObservation.internalRedex_is_recognized)
    (MonomorphicObservation.doubleArrow_is_recognized)
    (d := [.star]) (s := .var 0) (by exact .var rfl)

example :
    Conv (Ired.app (.var 1)) (D.app (.var 1)) ↔ Conv Ired D :=
  MonomorphicPoint.closed_arrow_observation_iff_kind
    (MonomorphicObservation.internalRedex_is_recognized)
    (MonomorphicObservation.doubleArrow_is_recognized)
    (d := [Rigid.high, .star, .arr .star .star]) (s := .var 1)
    (by exact .var rfl)

end AuditClient
