import FrontierResearch.Lowering.LocalShared
import FrontierResearch.Lowering.LocalResidual

/-! In λp.p p both variable lookups read the very same multi-column
declaration. The receiver asks for T and T → T. Its argument asks for U
twice and has precisely the whole type T expected by the receiver. -/
namespace FrontierResearch.Lowering.LocalSharedExample

open Problem5 Problem5.Omega OmegaTrace LocalKinding LocalProjection LocalClasses LocalShared
open GrowingObservations ConversionNormal

private abbrev u := Rigid.unitTy
private abbrev t := Ty.arr u (.arr u u)
private abbrev out := Ty.arr (.arr t t) t
private abbrev items := [input 1, input 0]

private def z : Spec where
  inputs := items
  kind := by
    rintro ⟨i, hi⟩
    cases i with
    | zero => exact input_first_kind 1
    | succ i =>
      cases i with
      | zero => exact input_first_kind 0
      | succ i => simp [items] at hi; omega
  body := .arr (.slot ⟨1, by decide⟩) (.arr (.slot ⟨0, by decide⟩) (.slot ⟨1, by decide⟩))

private abbrev recv := Ty.abs Rigid.unary (.app (.var 0) t)
private abbrev arg := Ty.abs Rigid.unary u
private theorem uk : F1.HasKind d u .star := .all (.arr (.var rfl) (.var rfl))
private theorem tk : F1.HasKind d t .star := .arr uk (.arr uk uk)
private theorem ouk : F1.HasKind d out .star := .arr (.arr tk tk) tk
private theorem rk : HasKind [] recv Rigid.high := .abs (.app (.var rfl) (F1.Embedding.hasKind_embed tk))
private theorem ak : HasKind [] arg Rigid.high := .abs (F1.Embedding.hasKind_embed uk)

private theorem receiver_type :
    Conv (instantiate (z.body.omega z.inputs 0) recv) (.arr t out) := by
  have i : Conv (.app recv (input 0)) t := Conv.beta.trans (Conv.beta (k := .star))
  have d : Conv (.app recv (input 1)) (.arr t t) := Conv.beta.trans (Conv.beta (k := .star))
  exact .arr i (.arr d i)

private theorem argument_type : Conv (instantiate (z.body.omega z.inputs 0) arg) t :=
  .arr .beta (.arr .beta .beta)

def bodyTrace : Trace [] [z.source] (.app (.var 0) (.var 0)) out :=
  .app (.conv (.inst (.var rfl z.source_kind) rk) receiver_type
    (F1.Embedding.hasKind_embed (.arr tk ouk)))
    (.conv (.inst (.var rfl z.source_kind) ak) argument_type (F1.Embedding.hasKind_embed tk))

theorem both_uses : Uses [some z] bodyTrace :=
  .app (.conv _ _ (.use z rfl rfl rk)) (.conv _ _ (.use z rfl rfl ak))

/-- T = U → U → U. The target binds p once and gives it the same two
ordinary quantified variables at both lookups. -/
theorem shared_self_application :
    HasType [] [] (.lam (.app (.var 0) (.var 0))) (.arr z.source out) ∧
      F1.HasType [] [] (.lam (.app (.var 0) (.var 0))) (.arr LocalResidual.scheme2 out) := by
  obtain ⟨s, f⟩ := close_one z bodyTrace both_uses
  have un : BetaNormal u := .all (.arr .var .var)
  have tn : BetaNormal t := .arr un (.arr un un)
  have onorm : BetaNormal out := .arr (.arr tn tn) tn
  rw [project_first (ouk (d := [])), key_of_normal _ onorm .refl] at f
  exact ⟨s, f⟩

end FrontierResearch.Lowering.LocalSharedExample
