import FrontierResearch.Lowering.LocalColumns
import FrontierResearch.Lowering.LocalConflict

/-! A two-column source producer whose two outputs differ and neither needs
a first-order representative at its original type. -/
namespace FrontierResearch.Lowering.LocalColumnsExample

open Problem5 Problem5.Omega LocalKinding LocalProjection LocalClasses
open GrowingObservations Representability

private abbrev slots := [input 0, input 1]
private abbrev one : Finite.SlotExpr slots := .slot ⟨0, by decide⟩
private abbrev two : Finite.SlotExpr slots := .slot ⟨1, by decide⟩
private abbrev expr : Finite.SlotExpr slots := .arr one (.arr two one)
private def inspect : Ty := .abs Rigid.unary (.app (.var 0) quantified)
private abbrev result (t : Ty) := Ty.arr t (.arr (.arr t t) t)

private theorem obs : HasKind (Rigid.high :: d) (.app (.var 0) Conversion.identity) .star :=
  .app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind Conversion.identity_kind))
private theorem qk : HasKind d quantified .star := .all (.arr obs obs)
private theorem fk : HasKind [] inspect Rigid.high := .abs (.app (.var rfl) qk)

private theorem at_zero : Conv (.app inspect (input 0)) quantified :=
  Conv.beta.trans (Conv.beta (k := .star))
private theorem at_one : Conv (.app inspect (input 1)) (.arr quantified quantified) :=
  Conv.beta.trans (Conv.beta (k := .star))

theorem first_column_has_no_representative :
    ¬ ∃ t, F1.HasKind [] t .star ∧ Conv (.app inspect (input 0)) t := by
  rintro ⟨t, ht, eq⟩
  exact no_component_representative ⟨t, ht, (Conv.beta (k := Rigid.unary)).trans (at_zero.sym.trans eq)⟩

private theorem project_q : project (qk (d := [])) = Rigid.unitTy := by
  change project (HasKind.all (HasKind.arr obs obs)) = _
  rw [project_all (HasKind.arr obs obs), project_arr obs obs,
    project_head (F1.Embedding.hasKind_embed (Shared.closed_kind Conversion.identity_kind))]
  rfl

/-- One real high instance gives Q and Q → Q in Fω. The same subject gets
U and U → U in the corresponding positions of its F₁ typing. -/
theorem heterogeneous_columns :
    HasType [] [] Term.kestrel (result quantified) ∧
      F1.HasType [] [] Term.kestrel (result Rigid.unitTy) := by
  have gs (i : Fin slots.length) : F1.HasKind [] (slots.get i) Finite.unaryKind := by
    rcases i with ⟨j, hj⟩
    cases j with
    | zero => exact input_first_kind 0
    | succ j =>
      cases j with
      | zero => exact input_first_kind 1
      | succ j => simp [slots] at hj; omega
  have sk : Finite.SlotTyping slots [] Term.kestrel expr := .lam (.lam (.var rfl))
  obtain ⟨h, hs, ht⟩ := LocalColumns.specialize expr sk gs fk
  have c : Conv (instantiate (expr.omega slots 0) inspect) (result quantified) :=
    .arr at_zero (.arr at_one at_zero)
  have qr : HasKind [] (result quantified) .star := .arr qk (.arr (.arr qk qk) qk)
  have normalized := project_conv h qr c
  change project h = project (HasKind.arr qk (HasKind.arr (HasKind.arr qk qk) qk)) at normalized
  rw [project_arr qk (HasKind.arr (HasKind.arr qk qk) qk),
    project_arr (HasKind.arr qk qk) qk, project_arr qk qk, project_q] at normalized
  rw [normalized] at ht
  exact ⟨.conv hs c qr, ht⟩

end FrontierResearch.Lowering.LocalColumnsExample
