import FrontierResearch.Lowering.ArrowRequests
import FrontierResearch.Lowering.IdentityDirectForm

/-! Recover the first-order body and all first-order inputs of a caller
from an actual unrestricted instantiation of a direct identity source. -/
namespace FrontierResearch.Lowering.DirectFamilyRows

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients OpenObservations DomainHeads BinderMaps SimultaneousInputs

/-- The information needed from one caller. The last conversion points
back to its original, closed request. -/
structure Row (as rs : List Kind) (t : Ty) where
  context : List Kind
  body : Ty
  inputs : List Ty
  first : F1.FirstContext context
  bodyKind : F1.HasKind (as ++ context) body .star
  inputKinds : FirstArguments (rs ++ context) as inputs
  endpoint : Conv (quantify context (resultBody as rs body inputs)) t

/-- Actual arguments to an outer prefix give a substitution for all its variables. -/
theorem outer_valid (args : Arguments d ks xs) :
    LocalSubstitution.Valid ks d (prefixSub xs) := by
  intro i k h
  apply SimultaneousInputs.valid args
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]

/-- An exact first-order arrow forces both source prefixes to be first-order.
Project all specialized inputs once, under the freshly opened result binders. -/
theorem of_arrow {outer as rs ds : List Kind} {vs xs : List Ty} {b dom cod t : Ty}
    (values : Arguments (rs ++ outer) as vs) (outerArgs : Arguments ds outer xs)
    (first : F1.FirstContext ds) (kd : F1.HasKind ds dom .star) (kr : F1.HasKind ds cod .star)
    (demandDom : Conv ((quantify as b).subst (prefixSub xs)) dom)
    (demandCod : Conv ((quantify rs ((shiftPast as rs b).subst (prefixSub vs))).subst (prefixSub xs)) cod)
    (back : Conv (quantify ds (.arr dom cod)) t) :
    F1.FirstContext as ∧ F1.FirstContext rs ∧ Nonempty (Row as rs t) := by
  let s := prefixSub xs
  let raw := b.subst (liftSubN as.length s)
  let ws := vs.map (fun x => x.subst (liftSubN rs.length s))
  have kw : Arguments (rs ++ ds) as ws := args_map values (lift_validN rs (outer_valid outerArgs))
  have dcv : Conv (quantify as raw) dom := by
    simpa only [IdentityDomain.quantify_subst] using demandDom
  have spec := result_sub as rs b vs (length_of_args values) s
  have rcv : Conv (quantify rs ((shiftPast as rs raw).subst (prefixSub ws))) cod := by
    rw [← (Ty.arr.inj spec).2]
    exact demandCod
  obtain ⟨lowAs, b', kb, bodyEq⟩ := ArrowRequests.first_prefix kd dcv
  obtain ⟨lowRs, r', kr', resultEq⟩ := ArrowRequests.first_prefix kr rcv
  obtain ⟨v, kv, obs⟩ := all_observations kw lowAs (first_append lowRs first)
  have actual : Conv ((shiftPast as rs b').subst (prefixSub ws)) r' :=
    (Rigid.raw_sub (convRename bodyEq.sym _) _).trans resultEq
  have restores := F1.Embedding.conv_embed (obs (shiftPast_kind kb) kr' actual)
  refine ⟨lowAs,lowRs,⟨⟨ds,b',v,first,kb,kv,?_⟩⟩⟩
  apply (quantify_conv ds (Conv.arr _ _)).trans back
  · exact (quantify_conv as bodyEq.sym).trans dcv
  · exact (quantify_conv rs (restores.trans resultEq.sym)).trans rcv

/-- The normalized arrow and its fresh local context come from the caller's
lookup derivation. Hence the first-order restrictions on the two inner
prefixes are conclusions even when the original declaration is unrestricted. -/
theorem from_lookup (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (resultBody as rs b vs)))
    (values : Arguments (rs ++ outer) as vs)
    (use : HasType [] [a] (.var 0) t) (kt : F1.HasKind [] t .star) :
    F1.FirstContext as ∧ F1.FirstContext rs ∧ Nonempty (Row as rs t) := by
  obtain ⟨ds,xs,D,R,ctx,args,kd,kr,cd,cr,back⟩ := ArrowRequests.extract ka shape use kt
  exact of_arrow values args ctx kd kr cd cr back

end FrontierResearch.Lowering.DirectFamilyRows
