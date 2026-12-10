import FrontierResearch.Lowering.IdentityLookup
import FrontierResearch.Lowering.SharedLookupExamples
import FrontierResearch.Problem5.F1.Q010

/-! A fixed-declaration boundary for the first supplier with a term application. -/
namespace FrontierResearch.Lowering.AppliedIdentityBoundary

open Problem5 Problem5.Omega ConversionKeys

private abbrev U := Rigid.unitTy
private abbrev D := Ty.all .star U
private abbrev op := Ty.arr U U
private abbrev result := Ty.arr D U
private abbrev requested := Ty.arr op result

private theorem kU : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kD : F1.HasKind d D .star := .all kU
private theorem kOp : F1.HasKind d op .star := .arr kU kU

/-- Church numeral one can instantiate its second argument inside f x.
The η-contracted identity cannot perform that change at the same closed
type, even in Fω. Both argument domains have closed F₁ inhabitants. -/
theorem contraction_loses_type :
    F1.HasType [] [] (F1.Q010.numeral 1) requested ∧
    (¬ HasType [] [] Term.identity requested) ∧
    F1.HasType [] [] Term.identity op ∧ F1.HasType [] [] Term.identity D := by
  have x := F1.HasType.var (i := 0) (g := [D,op]) (d := []) rfl kD
  have read : F1.HasType [] [D,op] (.var 0) U := F1.HasType.inst x kU
  have expanded : F1.HasType [] [] (F1.Q010.numeral 1) requested :=
    .lam kOp (.lam kD (.app (.var rfl kOp) read))
  refine ⟨expanded,?_,.lam kU (.var rfl kU),.gen (.gen (.lam (.var rfl) (.var rfl (.var rfl))))⟩
  intro short
  have lookup := IdentityLookup.body_lookup short (by simp) (F1.Embedding.hasKind_embed kOp)
    (F1.Embedding.hasKind_embed (F1.HasKind.arr kD kU))
  have equality := ObserverPairs.same_normal ((isNormal_iff op).1 (by decide))
    ((isNormal_iff result).1 (by decide)) (SharedLookupExamples.arrow_lookup lookup)
  exact (by decide : op ≠ result) equality

end FrontierResearch.Lowering.AppliedIdentityBoundary
