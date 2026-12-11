import FrontierResearch.Lowering.ParallelHead
import FrontierResearch.Lowering.CallCompatibleIdentity

/-! Two single judgments test how a polymorphic declaration acts on an
actual argument. Passing a bottom argument is weaker than passing every
type. The distinction is observable on a closed term computing identity. -/
namespace FrontierResearch.Lowering.BottomCalls
open Problem5 Problem5.Omega Subject SubjectPreservation CriticalDemands CallCompatibleIdentity

private abbrev bot := FreeHeadLowering.bottom
private theorem kb : F1.HasKind d bot .star := .all (.var rfl)

/-- With two free term variables, test one call on a bottom argument. -/
def Test (p : Ty) := F1.HasType [] [bot,p] (.app (.var 1) (.var 0)) bot

/-- With two free term variables and one fresh proper type X, test
whether an argument of type X may be returned at exactly X. -/
def Fresh (p : Ty) := F1.HasType [.star] [.var 0,p] (.app (.var 1) (.var 0)) (.var 0)

/-- The only call behavior needed to transmit a bottom result. -/
def Passes (p : Ty) : Prop := ∀ {d g f v}, F1.HasType d g f p →
  F1.HasType d g v bot → F1.HasType d g (.app f v) bot

private theorem in_kinds (h : F1.HasType [] g m a) : F1.HasType d g m a := by
  have shifted := F1Abstraction.type_subst (e := d) (s := Ty.var) h (by simp)
  have idSub : Ty.subst Ty.var = id := funext ConversionCore.tyIdentity
  simpa [idSub] using shifted

private theorem use_pair (atVars : F1.HasType d [a,p] (.app (.var 1) (.var 0)) t)
    (fn : F1.HasType d g f p) (arg : F1.HasType d g v a) : F1.HasType d g (.app f v) t := by
  let sub : Nat → Term := fun j => if j = 0 then v else f
  have wf : WellFormed d [a,p] := by
    intro z mem
    simp at mem
    rcases mem with rfl | rfl
    · exact F1.Boundary.typing_is_proper arg
    · exact F1.Boundary.typing_is_proper fn
  have hs : TypedSub d [a,p] g sub := by
    intro j s h
    cases j with
    | zero => cases h; exact arg
    | succ j => cases j with
      | zero => cases h; exact fn
      | succ j => simp at h
  exact typing_subst atVars wf hs

theorem test_iff (kp : F1.HasKind [] p .star) : Test p ↔ Passes p := by
  constructor
  · intro test d g f v fn arg
    exact use_pair (in_kinds test) fn arg
  · intro pass
    exact pass (.var rfl kp) (.var rfl kb)

/-- The full rule on every actual argument is equivalent to one judgment
at a fresh type. Both directions are about the same declaration p. -/
theorem fresh_iff (kp : F1.HasKind [] p .star) : Fresh p ↔ Calls p := by
  constructor
  · intro test d g f v t fn arg
    have kt := F1.Boundary.typing_is_proper arg
    have opened := F1Abstraction.type_subst (e := d) (s := fun _ => t) test (by
      intro j k h _
      cases j with
      | zero => cases h; exact kt
      | succ j => simp at h)
    have atVars : F1.HasType d [t,p] (.app (.var 1) (.var 0)) t := by
      simpa only [List.map_cons,List.map_nil,Ty.subst,Shared.closed_sub kp] using opened
    exact use_pair atVars fn arg
  · intro calls
    exact calls (.var rfl (Shared.closed_kind kp)) (.var rfl (.var rfl))

theorem of_calls (calls : Calls p) : Passes p := fun f v => calls f v

private theorem open_body (b : Term) : inst (rename (upRen Nat.succ) b) (.var 0) = b := by
  rw [inst,TermCandidates.subst_rename]
  have env : (fun i => one (.var 0) (upRen Nat.succ i)) = Term.var := by
    funext i
    cases i <;> rfl
  rw [env]
  exact (VariableSpine.subst_vars b id).trans (rename_id b)

/-- If the declaration passes all actual argument types, no lambda reduct
of its supplier may call its parameter anywhere, even in erased code. -/
theorem no_parameter_calls (typed : F1.HasType [] g u p) (wf : WellFormed [] g)
    (calls : Calls p) (path : Steps u (.lam b)) : UniformArrowOperand.calls 0 b = false := by
  have func : F1.HasType [.star] g (.lam b) p := in_kinds (typing_steps typed wf path)
  have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
  have fresh : F1.HasType [.star] (.var 0 :: g) (.var 0) (.var 0) := .var rfl kx
  have test := calls (typing_weaken_head func (.var 0)) fresh
  have body := typing_step test (ParallelHead.cons_wf kx (fun a mem => Shared.closed_kind (wf a mem))) (.beta _ _)
  rw [open_body] at body
  exact UniformArrowOperand.atomic_no_calls (F1.Embedding.hasType_embed body) rfl .refl

end FrontierResearch.Lowering.BottomCalls
