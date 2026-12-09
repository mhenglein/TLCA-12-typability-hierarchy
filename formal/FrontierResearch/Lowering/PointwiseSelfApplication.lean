import FrontierResearch.Lowering.GenericInterfaceSelectors
import FrontierResearch.Lowering.SchemeIntro
import FrontierResearch.Lowering.Inhabitation

/-! A self-application control for the pointwise carrier proposal.

The source term is δ = λp.p p.  Its higher-order source type uses a
constructor H to make the argument p itself an instance of p's domain.  The
ordinary F₁ typing δ : U → U is still available by instantiating p at U.
The pointwise body checker deliberately does not perform this implicit
instantiation at a variable head, so it rejects the open body.  Finally, if
one postulates the stronger shared selector declaration, specializing its
selector to the constant U constructor would make Ω = δ δ typable.  This is
only a conditional control on that declaration. -/
namespace FrontierResearch.Lowering.PointwiseSelfApplication

open Problem5 Problem5.Omega
open GenericInterfaceSelectors
open Finite (SlotExpr)
open ConversionCore

private abbrev unary : Kind := .arr .star .star
private abbrev high : Kind := .arr unary .star

def U : Ty := .all .star (.arr (.var 0) (.var 0))
def G : Ty := .abs .star (.var 0)

def S : Ty :=
  .all high (.arr (.app (.var 0) G) (.app (.var 0) G))
private def Sbody : Ty := .arr (.app (.var 0) G) (.app (.var 0) G)

def delta : Term := .lam (.app (.var 0) (.var 0))
def omega : Term := .app delta delta

private theorem u_kind : F1.HasKind [] U .star := by
  exact .all (.arr (.var rfl) (.var rfl))

private theorem g_kind : HasKind [] G unary := by
  exact .abs (.var rfl)

private theorem s_kind : HasKind [] S .star := by
  exact .all (.arr (.app (.var rfl) (ProducersSyntax.omega_closed g_kind))
    (.app (.var rfl) (ProducersSyntax.omega_closed g_kind)))

private def constS : Ty := .abs unary S

private theorem constS_kind : HasKind [] constS high := by
  exact .abs (ProducersSyntax.omega_closed s_kind)

private theorem p_source :
    HasType [] [S] (.var 0) S := .var rfl s_kind

private theorem p_source_function :
    HasType [] [S] (.var 0) (.arr S S) := by
  have h := HasType.inst p_source constS_kind
  have c : Conv (instantiate Sbody constS) (.arr S S) := by
    change Conv (.arr (.app constS G) (.app constS G)) (.arr S S)
    exact .arr .beta .beta
  exact .conv h c (.arr s_kind s_kind)

/-- The source self-application has the same closed type as its argument. -/
theorem delta_source :
    HasType [] [] delta (.arr S S) := by
  apply Problem5.Omega.HasType.lam s_kind
  exact .app p_source_function p_source

private theorem p_f1 :
    F1.HasType [] [U] (.var 0) U := .var rfl u_kind

/-- The same raw self-application body has an ordinary first-order typing. -/
theorem delta_f1 :
    F1.HasType [] [] delta (.arr U U) := by
  apply F1.HasType.lam u_kind
  have h := F1.HasType.inst p_f1 u_kind
  exact .app h p_f1

abbrev oneSlot : List Ty := [G]
def leaf : SlotExpr oneSlot := .slot ⟨0, by simp [oneSlot]⟩
def pattern : SlotExpr oneSlot := .arr leaf leaf

def carrier : Ty := carrierScheme 1 pattern pattern

def openBodyCheck : Bool :=
  SchemeIntro.checkAt [unary] [argumentScheme 1 (fun _ => .var 0) pattern]
    (.app (.var 0) (.var 0)) (argumentScheme 1 (fun _ => .var 0) pattern)

/-- The variable-head checker sees `p` as a universal scheme and does not
insert the instantiation required by `p p`.  This is a checker limitation,
not a proof that the stronger declaration is impossible. -/
theorem pointwise_check_rejects : openBodyCheck = false := by
  rfl

def constU : Ty := .abs .star U

private theorem constU_kind : F1.HasKind [] constU unary := by
  exact .abs (Inhabitation.kind_rename_succ u_kind)

def pConstU : Ty :=
  .all .star (.arr U U)

private theorem delta_generalized :
    F1.HasType [] [] delta pConstU := by
  have h := delta_f1
  have hw := TransportBoundaryMap.rename_typing (d := []) (e := [.star])
    (r := id) h (fun {_ _} hx => by simp at hx)
  have ru : U.rename id = U := by
    unfold U
    rfl
  rw [ConversionNormal.renameId] at hw
  apply F1.HasType.gen
  simpa [pConstU] using hw

def genericP : Ty :=
  .all .star (.arr (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0)))

private theorem carrier_shape : carrier =
    .all unary (.arr genericP genericP) := by
  rfl

private theorem pConstU_kind : F1.HasKind [] pConstU .star := by
  exact .all (.arr (Inhabitation.kind_rename_succ u_kind)
    (Inhabitation.kind_rename_succ u_kind))

private theorem p_const_conv :
    F1.Conv [] .star (instantiate genericP constU) pConstU := by
  change F1.Conv [] .star
    (.all .star (.arr (.app constU (.var 0)) (.app constU (.var 0))))
    (.all .star (.arr U U))
  have b : F1.Conv [.star] .star (.app constU (.var 0)) U := by
    exact F1.Conv.beta (d := [.star]) (j := .star) (b := U) (a := .var 0)
      (Inhabitation.kind_rename_succ
        (Inhabitation.kind_rename_succ u_kind))
      (.var rfl) (.all (.arr (.var rfl) (.var rfl)))
  exact .all (.arr b b)

/-- If the proposed shared selector declaration were available, specializing
its selector to the constant U constructor and applying δ to its generalized
form would type Ω. -/
theorem shared_declaration_implies_omega
    (h : F1.HasType [] [] delta carrier) :
    ∃ t, F1.HasType [] [] omega t := by
  rw [carrier_shape] at h
  have hs := F1.HasType.inst h constU_kind
  have hs' : F1.HasType [] [] delta (.arr pConstU pConstU) :=
    .conv hs (.arr p_const_conv p_const_conv) (.arr pConstU_kind pConstU_kind)
  refine ⟨pConstU, ?_⟩
  exact .app hs' delta_generalized

theorem shared_declaration_implies_omega_typable
    (h : F1.HasType [] [] delta carrier) :
    F1.Typable omega := by
  obtain ⟨t, ht⟩ := shared_declaration_implies_omega h
  exact ⟨[], [], t, trivial, (by intro a h; cases h), ht⟩

end FrontierResearch.Lowering.PointwiseSelfApplication
