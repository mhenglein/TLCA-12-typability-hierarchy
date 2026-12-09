import FrontierResearch.Lowering.LocalClasses

/-! An ordinary constructor is instantiated at a genuine lambda, creating a
redex. Its argument and body mention a quantified type that cannot retain its
original type up to F₁ conversion. -/
namespace FrontierResearch.Lowering.LocalOrdinaryExample

open Problem5 Problem5.Omega LocalKinding LocalTrace LocalClasses LocalProjection OmegaTrace
open Representability

private abbrev q := quantified
private abbrev gq := Ty.app (.var 0) q
private abbrev arg := Ty.abs .star (.arr (.var 0) q)
private abbrev out (x : Ty) := Ty.arr (.arr x x) (.arr x x)

private theorem obs : HasKind (Rigid.high :: d) (.app (.var 0) Conversion.identity) .star :=
  .app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind Conversion.identity_kind))
private theorem qk : HasKind d q .star := .all (.arr obs obs)
private theorem gk : HasKind [Rigid.unary] gq .star := .app (.var rfl) qk
private theorem ak : HasKind [] arg Rigid.unary := .abs (.arr (.var rfl) qk)
private theorem qProjects : project (qk (d := [])) = Rigid.unitTy := by
  change project (HasKind.all (HasKind.arr obs obs)) = _
  rw [project_all (HasKind.arr obs obs), project_arr obs obs,
    project_head (F1.Embedding.hasKind_embed (Shared.closed_kind Conversion.identity_kind))]
  rfl

def trace : Trace [] [] Term.identity (instantiate (.arr gq gq) arg) :=
  .inst (.gen (.lam gk (.var rfl gk))) ak

theorem covered_trace : covered trace := ⟨trivial, .ordinary rfl⟩

theorem nonrepresentable_input : ¬ ∃ t, F1.HasKind [] t .star ∧ Conv q t := by
  rintro ⟨t, ht, eq⟩
  exact no_component_representative ⟨t, ht, (Conv.beta (k := Rigid.unary)).trans eq⟩

theorem ordinary_higher_body :
    HasType [] [] Term.identity (out q) ∧ F1.HasType [] [] Term.identity (out Rigid.unitTy) := by
  have eq : Conv (instantiate (.arr gq gq) arg) (out q) := .arr .beta .beta
  have hk : HasKind [] (out q) .star := .arr (.arr qk qk) (.arr qk qk)
  have ht := lower trace (covered_accepts trace covered_trace) Env.nil
  rw [project_conv (proper trace.typing) hk eq] at ht
  change F1.HasType [] [] Term.identity (project (HasKind.arr (HasKind.arr qk qk) (HasKind.arr qk qk))) at ht
  rw [project_arr (HasKind.arr qk qk) (HasKind.arr qk qk), project_arr qk qk, qProjects] at ht
  exact ⟨.conv trace.typing eq hk, ht⟩

end FrontierResearch.Lowering.LocalOrdinaryExample
