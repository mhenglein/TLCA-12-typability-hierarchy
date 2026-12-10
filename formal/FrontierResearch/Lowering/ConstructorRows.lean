import FrontierResearch.Lowering.ConstructorForm
import FrontierResearch.Lowering.ArrowRequests
import FrontierResearch.Lowering.DependentExtraction
import FrontierResearch.Lowering.DirectFamilyRows
import FrontierResearch.Lowering.BinderMaps

/-! A single first-order row for both sides of a quantified constructor.

The source operator and its operand use the same constructor-argument list.
The theorem below recovers one first-order replacement list for both observed
templates, rather than projecting the domain and result independently.
-/
namespace FrontierResearch.Lowering.ConstructorRows

open Problem5 Problem5.Omega OpenObservations FiniteClients DomainHeads BinderMaps
open SimultaneousInputs

/-- A first-order local row for `ConstructorForm.body`.

`domain` and `result` are templates under the shared `ks` prefix. `values`
is one first-order list used by both endpoint observations. -/
structure Row (ks : List Kind) (t : Ty) where
  context : List Kind
  domain : Ty
  result : Ty
  values : List Ty
  first : F1.FirstContext context
  domainKind : F1.HasKind (ks ++ context) domain .star
  resultKind : F1.HasKind (ks ++ context) result .star
  valueKinds : FirstArguments context ks values
  endpoint : Conv (quantify context (ConstructorForm.body ks domain result values)) t

/-- Recover one shared first-order constructor list from an actual closed
lookup. The source type may have arbitrary outer constructors and syntax.

The first-order status of `ks` is derived from its visible quantified operator
prefix. The result list is chosen once and then used for both the domain and
codomain observations. -/
theorem from_lookup {a : Ty} {outer ks : List Kind} {domain result : Ty}
    {values : List Ty} (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (ConstructorForm.body ks domain result values)))
    (input : Arguments outer ks values)
    (use : HasType [] [a] (.var 0) t) (kt : F1.HasKind [] t .star) :
    F1.FirstContext ks ∧ Nonempty (Row ks t) := by
  obtain ⟨ds, params, D, R, ctx, args, kD, kR, dom, cod, back⟩ :=
    ArrowRequests.extract ka shape use kt
  let s := prefixSub params
  let B := domain.subst (liftSubN ks.length s)
  let C := result.subst (liftSubN ks.length s)
  let V := values.map (fun v => v.subst s)
  have formSub := ConstructorForm.body_sub ks domain result values
    (length_of_args input) s
  have operatorEq : Conv (quantify ks (.arr B C)) D := by
    rw [← (Ty.arr.inj formSub).1]
    exact dom
  have operandEq : Conv (.arr (B.subst (prefixSub V)) (C.subst (prefixSub V))) R := by
    rw [← (Ty.arr.inj formSub).2]
    exact cod
  obtain ⟨low, opBody, kOpBody, opBodyEq⟩ := ArrowRequests.first_prefix kD operatorEq
  obtain ⟨B', C', kB', kC', bodyB, bodyC⟩ :=
    DependentExtraction.arrow_parts_f1 kOpBody opBodyEq
  obtain ⟨P, Q, kP, kQ, operandP, operandQ⟩ :=
    DependentExtraction.arrow_parts_f1 kR operandEq
  have actualParams : LocalSubstitution.Valid outer ds s :=
    DirectFamilyRows.outer_valid args
  obtain ⟨v, kv, observes⟩ :=
    SimultaneousInputs.all_observations (args_map input actualParams) low ctx
  have domainObserved : Conv (B'.subst (prefixSub v)) P := by
    exact F1.Embedding.conv_embed
      (observes kB' kP ((Rigid.raw_sub bodyB.sym (prefixSub V)).trans operandP))
  have resultObserved : Conv (C'.subst (prefixSub v)) Q := by
    exact F1.Embedding.conv_embed
      (observes kC' kQ ((Rigid.raw_sub bodyC.sym (prefixSub V)).trans operandQ))
  have operatorTo : Conv (quantify ks (.arr B' C')) D := by
    exact (quantify_conv ks (.arr bodyB.sym bodyC.sym)).trans operatorEq
  have operandTo : Conv (.arr P Q) R :=
    (Conv.arr operandP operandQ).sym.trans operandEq
  refine ⟨low, ⟨⟨ds, B', C', v, ctx, kB', kC', kv, ?_⟩⟩⟩
  apply (quantify_conv ds ?_).trans back
  exact .arr operatorTo ((Conv.arr domainObserved resultObserved).trans operandTo)

end FrontierResearch.Lowering.ConstructorRows
