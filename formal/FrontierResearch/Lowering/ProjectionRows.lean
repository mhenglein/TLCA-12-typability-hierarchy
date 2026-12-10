import FrontierResearch.Lowering.ProjectionForm
import FrontierResearch.Lowering.DirectFamilyRows
import FrontierResearch.Lowering.DependentExtraction

/-! Read both arrows of the first projection from an actual first-order
request. Its intermediate binders may scope the discarded type. -/
namespace FrontierResearch.Lowering.ProjectionRows

open Problem5 Problem5.Omega ConversionNormal FiniteClients OpenObservations
  DomainHeads BinderMaps SimultaneousInputs

/-- One caller's first-order types and simultaneous inputs, with the
conversion that recovers its original requested type. -/
structure Row (as ms rs : List Kind) (t : Ty) where
  context : List Kind
  retained : Ty
  discarded : Ty
  inputs : List Ty
  first : F1.FirstContext context
  retainedKind : F1.HasKind (as ++ context) retained .star
  discardedKind : F1.HasKind (ms ++ context) discarded .star
  inputKinds : FirstArguments ((rs ++ ms) ++ context) as inputs
  endpoint : Conv (quantify context (ProjectionForm.body as ms rs retained discarded inputs)) t

/-- A genuine caller forces all three local prefixes to be first-order.
The outer prefix and the constructor values used in Fω remain unrestricted. -/
theorem from_lookup (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (ProjectionForm.body as ms rs b e vs)))
    (values : Arguments ((rs ++ ms) ++ outer) as vs)
    (use : HasType [] [a] (.var 0) t) (kt : F1.HasKind [] t .star) :
    F1.FirstContext as ∧ F1.FirstContext ms ∧ F1.FirstContext rs ∧ Nonempty (Row as ms rs t) := by
  obtain ⟨ds,xs,D,R,ctx,args,kD,kR,dom,cod,back⟩ := ArrowRequests.extract ka shape use kt
  let s := prefixSub xs
  let raw := b.subst (liftSubN as.length s)
  let discard := e.subst (liftSubN ms.length s)
  let ws := vs.map (fun x => x.subst (liftSubN (rs ++ ms).length s))
  let result := (shiftPast as (rs ++ ms) raw).subst (prefixSub ws)
  have kInputs : Arguments ((rs ++ ms) ++ ds) as ws :=
    args_map values (lift_validN (rs ++ ms) (DirectFamilyRows.outer_valid args))
  have domain : Conv (quantify as raw) D := by
    simpa only [IdentityDomain.quantify_subst] using dom
  have codomain : Conv (quantify ms (.arr discard (quantify rs result))) R := by
    rw [← (Ty.arr.inj (ProjectionForm.body_sub as ms rs b e vs (length_of_args values) s)).2]
    exact cod
  obtain ⟨lowA,b',kb,bodyEq⟩ := ArrowRequests.first_prefix kD domain
  obtain ⟨lowM,middle,km,middleEq⟩ := ArrowRequests.first_prefix kR codomain
  obtain ⟨e',right,ke,kr,discardEq,rightEq⟩ := DependentExtraction.arrow_parts_f1 km middleEq
  obtain ⟨lowR,r',kr',resultEq⟩ := ArrowRequests.first_prefix kr rightEq
  have firstAll := first_append (first_append lowR lowM) ctx
  obtain ⟨v,kv,observe⟩ := all_observations kInputs lowA firstAll
  have resultKind : F1.HasKind ((rs ++ ms) ++ ds) r' .star := by
    simpa only [List.append_assoc] using kr'
  have actual : Conv ((shiftPast as (rs ++ ms) b').subst (prefixSub ws)) r' :=
    (Rigid.raw_sub (convRename bodyEq.sym _) _).trans resultEq
  have observed := F1.Embedding.conv_embed (observe (shiftPast_kind kb) resultKind actual)
  have restoreResult := quantify_conv rs (observed.trans resultEq.sym)
  refine ⟨lowA,lowM,lowR,⟨⟨ds,b',e',v,ctx,kb,ke,kv,?_⟩⟩⟩
  apply (quantify_conv ds (Conv.arr _ _)).trans back
  · exact (quantify_conv as bodyEq.sym).trans domain
  · exact (quantify_conv ms (Conv.arr discardEq.sym restoreResult)).trans codomain

end FrontierResearch.Lowering.ProjectionRows
