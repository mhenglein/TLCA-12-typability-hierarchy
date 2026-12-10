import FrontierResearch.Lowering.QuantifiedClients

/-! Two clients bind different kinds of constructor. Both argument domains
are inhabited and both quantifiers affect the requested type. -/
namespace FrontierResearch.Lowering.QuantifiedExamples

open Problem5 Problem5.Omega QuantifiedDomain QuantifiedClients

private abbrev U := Rigid.unitTy
private abbrev κ := Rigid.unary
private abbrev V := Ty.abs .star (.var 0)
private abbrev A := highSource κ V
private abbrev endo (t : Ty) := Ty.arr t t
private abbrev keep (t : Ty) := Ty.arr t (endo t)
private abbrev one := endo (.app (.var 0) (.var 1))
private abbrev two := keep (.app (.var 0) (.app (.var 1) U))
private abbrev tOne := Ty.all .star (.arr (.all κ one) (endo (.var 0)))
private abbrev tTwo := Ty.all κ (.arr (.all κ two) (keep (.app (.var 0) U)))

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kv : F1.HasKind [] V κ := .abs (.var rfl)
private theorem first : F1.HasKind [] tOne .star :=
  let x : F1.HasKind [κ, .star] (.app (.var 0) (.var 1)) .star := .app (.var rfl) (.var rfl)
  .all (.arr (.all (.arr x x)) (.arr (.var rfl) (.var rfl)))
private theorem second : F1.HasKind [] tTwo .star :=
  let x : F1.HasKind [κ, κ] (.app (.var 0) (.app (.var 1) U)) .star := .app (.var rfl) (.app (.var rfl) ku)
  let y : F1.HasKind [κ] (.app (.var 0) U) .star := .app (.var rfl) ku
  .all (.arr (.all (.arr x (.arr x x))) (.arr y (.arr y y)))

private theorem use_one : HasType [] [A] (.var 0) tOne := by
  have x : F1.HasKind [κ,.star] (.app (.var 0) (.var 1)) .star := .app (.var rfl) (.var rfl)
  apply HasType.gen
  exact .conv (high_request kv (F1.HasKind.arr x x)) (.arr .refl (.arr .beta .beta))
    (LocalTrace.unAll (F1.Embedding.hasKind_embed first))

private theorem use_two : HasType [] [A] (.var 0) tTwo := by
  have x : F1.HasKind [κ,κ] (.app (.var 0) (.app (.var 1) U)) .star := .app (.var rfl) (.app (.var rfl) ku)
  apply HasType.gen
  exact .conv (high_request kv (F1.HasKind.arr x (.arr x x))) (.arr .refl (.arr .beta (.arr .beta .beta)))
    (LocalTrace.unAll (F1.Embedding.hasKind_embed second))

/-- There is one closed first-order declaration for both polymorphic requests.
Opening the first at U also shows why the usual identity scheme alone fails. -/
theorem different_prefixes :
    HasType [] [] Term.identity A ∧ HasType [] [A] (.var 0) tOne ∧ HasType [] [A] (.var 0) tTwo ∧
    F1.HasType [.star] [] Term.identity (.all κ one) ∧
    F1.HasType [κ] [] (.lam (.lam (.var 1))) (.all κ two) ∧
    (¬ HasType [] [U] (.var 0) tOne) ∧
    ∃ p, F1.HasType [] [] Term.identity p ∧
      F1.HasType [] [p] (.var 0) tOne ∧ F1.HasType [] [p] (.var 0) tTwo := by
  have x : F1.HasKind [κ,.star] (.app (.var 0) (.var 1)) .star := .app (.var rfl) (.var rfl)
  have y : F1.HasKind [κ,κ] (.app (.var 0) (.app (.var 1) U)) .star := .app (.var rfl) (.app (.var rfl) ku)
  refine ⟨high_identity (F1.Embedding.hasKind_embed kv), use_one, use_two,
    .gen (.lam x (.var rfl x)), .gen (.lam y (.lam y (.var rfl y))), ?_, ?_⟩
  · intro bad
    have openArrow := HasType.inst bad (F1.Embedding.hasKind_embed (d := []) ku)
    exact NormalInversion.arrow_not_all (IdentitySchemes.unit_endpoints (by rfl) openArrow).sym
  · let types (i : Fin 2) := if i = 0 then tOne else tTwo
    have kinds (i : Fin 2) : F1.HasKind [] (types i) .star := by
      dsimp [types]; split <;> first | exact first | exact second
    have uses (i : Fin 2) : HasType [] [A] (.var 0) (types i) := by
      dsimp [types]; split <;> first | exact use_one | exact use_two
    obtain ⟨p, term, h⟩ := all_finite kv types kinds uses
    exact ⟨p, term, h 0, h 1⟩

end FrontierResearch.Lowering.QuantifiedExamples
