import FrontierResearch.Lowering.ProjectionSource
import FrontierResearch.Lowering.ConstructorSource

/-! One bare type of K forces a universal below its second arrow in any
shared declaration. A call which stops after one argument can observe it. -/
namespace FrontierResearch.Lowering.PartialProjectionConflict

open Problem5 Problem5.Omega ConversionCore ConversionNormal FiniteClients
open OpenObservations DomainHeads BinderMaps

/-- D is a closed arrow inhabited by the identity. -/
abbrev D := Ty.arr Rigid.unitTy Rigid.unitTy

/-- K may return its first argument under a fresh unused universal. -/
def bare : Ty := .arr D (.arr D (.all .star D))

private theorem properD : F1.HasKind d D .star := by
  have u : F1.HasKind d Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
  exact .arr u u

/-- Both sides of the proposed simultaneous use are separately inhabited;
the partially applied projection is tested before any second argument. -/
theorem individual : F1.HasType d g Term.kestrel bare ∧
    F1.HasType d g (.app Term.kestrel Term.identity) (.arr D D) := by
  constructor
  · exact .lam properD (.lam properD (.gen (.var (i := 1) rfl properD)))
  · have u : F1.HasKind d Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
    exact .app (.lam properD (.lam properD (.var (i := 1) rfl properD))) (.lam u (.var rfl u))

/-- Read a variable at an arrow when its declaration is convertible to
a quantified arrow. The same list instantiates both arrow endpoints. -/
private theorem read_arrow (shape : Conv p (quantify qs (.arr left right))) (slot : g[i]? = some p)
    (typed : HasType d g (.var i) (.arr a b)) :
    ∃ xs, Arguments d qs xs ∧ Conv (left.subst (prefixSub xs)) a ∧
      Conv (right.subst (prefixSub xs)) b := by
  cases LookupNormalForm.of_hasType typed rfl slot with
  | gen _ eq _ => exact (NormalInversion.arrow_not_all eq.sym).elim
  | elim e =>
    obtain ⟨keep, done_, xs, split, args, cv⟩ := ArrowRequests.eliminate_arrow shape.sym e
    rcases keep.eq_nil_or_concat with rfl | ⟨rest, k, last⟩
    · have same : qs = done_ := by simpa using split
      subst done_
      exact ⟨xs, args, RigidAtoms.conv_arr_parts cv⟩
    · rw [last, List.concat_eq_append, IdentityDomainClass.quantify_append] at cv
      exact (NormalInversion.arrow_not_all cv.sym).elim

private theorem empty_at_arrow {qs : List Kind} (cv : Conv (quantify qs t) (.arr a b)) : qs = [] := by
  rcases qs.eq_nil_or_concat with nil | ⟨rest, k, last⟩
  · exact nil
  · rw [last, List.concat_eq_append, IdentityDomainClass.quantify_append] at cv
    exact (NormalInversion.arrow_not_all cv.sym).elim

/-- Every closed Fω declaration of K that supplies the bare request rules
out even a single partial call at this function type, with any actual operand. -/
theorem incompatible (src : HasType [] [] Term.kestrel p)
    (request : HasType [] [p] (.var 0) bare) (slot : g[i]? = some p) :
    ¬ HasType d g (.app (.var i) v) (.arr a D) := by
  obtain ⟨outer, as, ms, rs, b, e, vs, _, _, args, shape⟩ := ProjectionSource.from_kestrel src
  obtain ⟨xs, _, dom, cod⟩ := read_arrow (qs := outer) shape (i := 0) rfl request
  rw [IdentityDomain.quantify_subst] at dom cod
  obtain rfl := empty_at_arrow dom
  obtain rfl := empty_at_arrow cod
  cases args
  have result := (RigidAtoms.conv_arr_parts cod).2
  have nonempty : rs ≠ [] := by
    rintro rfl
    have unshift : shiftPast [] [] b = b := by
      simp only [shiftPast, List.length_nil, liftRenN, Nat.zero_add]
      exact renameId b
    change Conv (((shiftPast [] [] b).subst Ty.var).subst (prefixSub xs)) (.all .star D) at result
    rw [unshift, tyIdentity] at result
    exact NormalInversion.arrow_not_all (dom.sym.trans result)
  intro partialUse
  obtain ⟨_, c, operator, _, finish⟩ := ApplicationResultRead.at_arrow.mp partialUse
  obtain ⟨ys, _, _, middle⟩ := read_arrow (qs := outer) shape slot operator
  let r := (shiftPast [] (rs ++ []) b).subst (prefixSub [])
  change Conv (.arr (e.subst (prefixSub ys)) ((quantify rs r).subst (prefixSub ys))) c at middle
  obtain ⟨zs, empty, _, stop⟩ := read_arrow (qs := []) middle.sym (i := 0) rfl finish
  cases empty
  change Conv (((quantify rs r).subst (prefixSub ys)).subst Ty.var) D at stop
  rw [tyIdentity, IdentityDomain.quantify_subst] at stop
  exact nonempty (empty_at_arrow stop)

end FrontierResearch.Lowering.PartialProjectionConflict
