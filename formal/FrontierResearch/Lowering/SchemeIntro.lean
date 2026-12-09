import FrontierResearch.Lowering.LocalShared

/-!
# A small certified scheme-introduction checker

This module is intentionally a *success fragment*, not a decision procedure for
all F₁ typings.  It recognizes the closed K subject
`λx.λy.x` when the recovered finite body is the corresponding two-column
arrow skeleton.  The checker does not receive a target derivation: it computes
from the raw subject and the recovered `LocalShared.Spec` alone.

The proof below separates the two computational steps.  First, a structural
`SlotTyping` skeleton is replayed in F₁ under an arbitrary live term context.
Second, `z.inputs.length` ordinary `∀★` binders are introduced.  Thus the
completeness claim is exact: this checker is complete for the single K-shaped
normal lambda fragment recognized by `kShape`, and says nothing about beta
conversion, neutral spines, or other normal forms.
-/

namespace FrontierResearch
namespace Lowering
namespace SchemeIntro

open Problem5
open Problem5.Omega
open Problem5.F1
open Finite
open FiniteClients
open LocalShared

/-! ## The computable fragment -/

/-- The two-column K-shaped finite body.  The test is index-based, so it also
allows unused additional input columns; all of them are still introduced in
the target scheme. -/
def kShape : Finite.SlotExpr slots → Bool
  | .arr (.slot i) (.arr (.slot j) (.slot k)) =>
      (i.val == 1) && (j.val == 0) && (k.val == 1)
  | _ => false

/-- A raw, computable success test for the K-shaped introduction fragment. -/
def check (d : List Kind) (g : List Ty) (m : Term)
    (z : LocalShared.Spec) : Bool :=
  (m == Term.kestrel) && kShape z.body

/-! ## Context bookkeeping -/

/-- F₁ kinding is stable when unrelated declarations are appended to the
kind context.  This is the weakening needed by a live target kind context. -/
theorem kind_append {d e : List Kind} {t : Ty} {k : Kind}
    (h : F1.HasKind d t k) : F1.HasKind (d ++ e) t k := by
  simpa only [ConversionCore.tyIdentity] using
    (F1.Boundary.kind_subst (e := d ++ e) (s := Ty.var) h (by
      intro i j hi hj
      apply F1.HasKind.var
      obtain ⟨hi', hij⟩ := List.getElem?_eq_some_iff.mp hi
      rw [List.getElem?_append_left hi']
      exact List.getElem?_eq_some_iff.mpr ⟨hi', hij⟩))

/-- Replay a slot skeleton with arbitrary live target terms appended to its
term context.  The slot variables occupy the nearest declarations, so the
live context is not inspected by the skeleton. -/
theorem first_slotTyping_live {slots : List Ty}
    (hSlots : Finite.FirstSlotFamily slots)
    {ctx : List (Finite.SlotExpr slots)} {m : Term}
    {a : Finite.SlotExpr slots}
    (h : Finite.SlotTyping slots ctx m a)
    (d : List Kind) (g : List Ty) :
    F1.HasType (List.replicate slots.length (.star : Kind) ++ d)
      (Finite.slotCtxFirst slots ctx ++ g) m (a.first slots 0) := by
  induction h generalizing d g with
  | @var ctx i a hlookup =>
      have hmap := Finite.map_getElem? (fun e => e.first slots 0) hlookup
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      apply F1.HasType.var
      · simp only [Finite.slotCtxFirst]
        have hi' : i < (ctx.map (fun e => e.first slots 0)).length := by
          simpa using hi
        exact (List.getElem?_append_left hi').trans hmap
      · exact kind_append (Finite.first_kind slots hSlots 0 _)
  | lam hbody ih =>
      simpa [Finite.SlotExpr.first, Finite.slotCtxFirst] using
        (F1.HasType.lam
          (kind_append (Finite.first_kind slots hSlots 0 _)) (ih d g))
  | app hfun harg ihfun iharg =>
      exact F1.HasType.app (by
        simpa only [Finite.SlotExpr.first] using ihfun d g) (by
        simpa only [Finite.SlotExpr.first] using iharg d g)

/-- Introduce an arbitrary number of leading ordinary `∀★` binders while
shifting every live term declaration exactly as F₁'s `gen` rule requires. -/
theorem generalize_many (n : Nat)
    (h : F1.HasType (List.replicate n (.star : Kind) ++ d)
      (g.map (renameDepth n)) m t) :
    F1.HasType d g m (Finite.closeSlots n t) := by
  induction n generalizing d g t with
  | zero => simpa [renameDepth, Finite.closeSlots] using h
  | succ n ih =>
      apply ih
      apply F1.HasType.gen
      simpa [List.replicate_succ, List.map_map, Function.comp_def,
        renameDepth] using h

/-- A slot skeleton can be closed under all of its observed columns in any
kind context and beside any live term declarations. -/
theorem first_slotTyping_closed_live {slots : List Ty}
    (hSlots : Finite.FirstSlotFamily slots)
    {m : Term} {a : Finite.SlotExpr slots}
    (h : Finite.SlotTyping slots [] m a)
    (d : List Kind) (g : List Ty) :
    F1.HasType d g m (Finite.closeSlots slots.length (a.first slots 0)) := by
  have hbody := first_slotTyping_live hSlots h d
    (g.map (renameDepth slots.length))
  exact generalize_many slots.length hbody

/-! ## The K recovery theorem -/

private theorem kShape_eq {slots : List Ty} {e : Finite.SlotExpr slots}
    (h : kShape e = true) :
    ∃ (i₁ i₀ : Fin slots.length),
      i₁.val = 1 ∧ i₀.val = 0 ∧
      e = .arr (.slot i₁) (.arr (.slot i₀) (.slot i₁)) := by
  cases e with
  | slot i => simp [kShape] at h
  | arr a b =>
      cases a with
      | slot i₁ =>
          cases b with
          | slot i => simp [kShape] at h
          | all _ => simp [kShape] at h
          | arr b₀ b₁ =>
              cases b₀ with
              | slot i₀ =>
                  cases b₁ with
                  | slot i₂ =>
                      simp only [kShape] at h
                      have hh := Bool.and_eq_true_iff.mp h
                      have hh' := Bool.and_eq_true_iff.mp hh.1
                      have hi₁ := beq_iff_eq.mp hh'.1
                      have hi₀ := beq_iff_eq.mp hh'.2
                      have hi₂ := beq_iff_eq.mp hh.2
                      refine ⟨i₁, i₀, hi₁, hi₀, ?_⟩
                      have hi₂' : i₂ = i₁ :=
                        Fin.ext (hi₂.trans hi₁.symm)
                      exact congrArg
                        (fun i : Fin slots.length =>
                          Finite.SlotExpr.arr (Finite.SlotExpr.slot i₁)
                            (Finite.SlotExpr.arr (Finite.SlotExpr.slot i₀)
                              (Finite.SlotExpr.slot i))) hi₂'
                  | arr _ _ => simp [kShape] at h
                  | all _ => simp [kShape] at h
              | arr _ _ => simp [kShape] at h
              | all _ => simp [kShape] at h
      | arr _ _ => simp [kShape] at h
      | all _ => simp [kShape] at h
  | all _ => simp [kShape] at h

private theorem kestrel_skeleton {slots : List Ty}
    {i₁ i₀ : Fin slots.length}
    (h₁ : i₁.val = 1) (h₀ : i₀.val = 0) :
    Finite.SlotTyping slots [] Term.kestrel
      (.arr (.slot i₁) (.arr (.slot i₀) (.slot i₁))) := by
  apply Finite.SlotTyping.lam
  apply Finite.SlotTyping.lam
  apply Finite.SlotTyping.var
  simp [h₁, h₀]

/-- The requested kernel-certified checker soundness theorem. -/
theorem sound (h : check d g m z = true) :
    F1.HasType d g m z.target := by
  have hm : m = Term.kestrel := by
    have hm' := (Bool.and_eq_true_iff.mp h).1
    exact beq_iff_eq.mp hm'
  have he := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨i₁, i₀, hi₁, hi₀, hbody⟩ := kShape_eq he
  subst m
  change F1.HasType d g Term.kestrel
    (Finite.closeSlots z.inputs.length (z.body.first z.inputs 0))
  rw [hbody]
  have hSlots : Finite.FirstSlotFamily z.inputs :=
    (Finite.of_closed_kinding z.kind).2.1
  have hskeleton := kestrel_skeleton hi₁ hi₀
  simpa [LocalShared.Spec.target, FiniteClients.lowScheme] using
    first_slotTyping_closed_live hSlots hskeleton d g

/-! ## A concrete two-column K client -/

def twoColumnKSpec : LocalShared.Spec where
  inputs := [Finite.unaryIdentity, Finite.unaryIdentity]
  kind := by
    intro i
    have hi : i.val < 2 := by simpa using i.isLt
    have hval : i.val = 0 ∨ i.val = 1 := by omega
    rcases hval with hval | hval
    · have hi' : i = ⟨0, by decide⟩ := Fin.ext hval
      subst i
      exact Finite.first_unaryIdentity []
    · have hi' : i = ⟨1, by decide⟩ := Fin.ext hval
      subst i
      exact Finite.first_unaryIdentity []
  body := .arr (.slot ⟨1, by decide⟩)
    (.arr (.slot ⟨0, by decide⟩) (.slot ⟨1, by decide⟩))

theorem twoColumnK :
    F1.HasType [] [] Term.kestrel twoColumnKSpec.target := by
  apply sound (d := []) (g := []) (m := Term.kestrel) (z := twoColumnKSpec)
  decide

theorem twoColumnK_checked :
    check [] [] Term.kestrel twoColumnKSpec = true := by
  rfl

end SchemeIntro
end Lowering
end FrontierResearch
