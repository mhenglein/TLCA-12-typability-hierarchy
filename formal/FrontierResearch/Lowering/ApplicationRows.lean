import FrontierResearch.Lowering.ApplicationForm
import FrontierResearch.Lowering.DirectFamilyRows
import FrontierResearch.Lowering.DependentExtraction

/-! Recover the two instantiations from each actual first-order caller.
They meet at the same term application. Both local binder lists may be
unrestricted in the source. -/
namespace FrontierResearch.Lowering.ApplicationRows

open Problem5 Problem5.Omega OpenObservations FiniteClients DomainHeads BinderMaps SimultaneousInputs

/-- First-order types and instantiations for one caller in its own context. -/
structure Row (xs zs : List Kind) (t : Ty) where
  context : List Kind
  argumentBody : Ty
  resultBody : Ty
  before : List Ty
  afterCall : List Ty
  first : F1.FirstContext context
  argumentKind : F1.HasKind (xs ++ context) argumentBody .star
  resultKind : F1.HasKind (zs ++ context) resultBody .star
  beforeKinds : FirstArguments context xs before
  afterKinds : FirstArguments context zs afterCall
  endpoint : Conv (quantify context (ApplicationForm.body xs zs argumentBody resultBody before afterCall)) t

/-- Recover a quantified body and one vector of first-order inputs. Both
the scheme and its observed instance convert back to the original types. -/
private theorem recover (ctx : F1.FirstContext d) (args : Arguments d ks vs)
    (ka : F1.HasKind d a .star) (kt : F1.HasKind d t .star)
    (poly : Conv (quantify ks b) a) (instanceEq : Conv (b.subst (prefixSub vs)) t) :
    F1.FirstContext ks ∧ ∃ b' us,
      F1.HasKind (ks ++ d) b' .star ∧ FirstArguments d ks us ∧
      Conv b' b ∧ Conv (b'.subst (prefixSub us)) (b.subst (prefixSub vs)) := by
  obtain ⟨low,b',kb,bodyEq⟩ := ArrowRequests.first_prefix ka poly
  obtain ⟨us,ku,observes⟩ := all_observations args low ctx
  have exactAt := observes kb kt ((Rigid.raw_sub bodyEq.sym _).trans instanceEq)
  exact ⟨low,b',us,kb,ku,bodyEq.sym,(F1.Embedding.conv_embed exactAt).trans instanceEq.sym⟩

/-- The input and output quantifiers visible in any actual first-order
request have first-order kinds. Its implicit constructor arguments can be
replaced while preserving the intermediate type and the entire request. -/
theorem from_lookup (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (ApplicationForm.body xs zs b c vs ws)))
    (input : Arguments outer xs vs) (output : Arguments outer zs ws)
    (use : HasType [] [a] (.var 0) t) (kt : F1.HasKind [] t .star) :
    F1.FirstContext xs ∧ F1.FirstContext zs ∧ Nonempty (Row xs zs t) := by
  obtain ⟨ds,params,D,R,ctx,args,kD,kR,dom,cod,back⟩ := ArrowRequests.extract ka shape use kt
  let s := prefixSub params
  let B := b.subst (liftSubN xs.length s)
  let C := c.subst (liftSubN zs.length s)
  let V := vs.map (fun v => v.subst s)
  let W := ws.map (fun w => w.subst s)
  have formSub := ApplicationForm.body_sub xs zs b c vs ws (length_of_args input) (length_of_args output) s
  have operatorEq : Conv (.arr (B.subst (prefixSub V)) (quantify zs C)) D := by
    rw [← (Ty.arr.inj formSub).1]
    exact dom
  have operandEq : Conv (.arr (quantify xs B) (C.subst (prefixSub W))) R := by
    rw [← (Ty.arr.inj formSub).2]
    exact cod
  obtain ⟨di,polyC,kdi,kpolyC,cvI,cvPolyC⟩ := DependentExtraction.arrow_parts_f1 kD operatorEq
  obtain ⟨polyB,ro,kpolyB,kro,cvPolyB,cvO⟩ := DependentExtraction.arrow_parts_f1 kR operandEq
  have actualParams : LocalSubstitution.Valid outer ds s := DirectFamilyRows.outer_valid args
  obtain ⟨lowX,b',v',kb,kv,schemeB,instB⟩ := recover ctx (args_map input actualParams)
    kpolyB kdi cvPolyB cvI
  obtain ⟨lowZ,c',w',kc,kw,schemeC,instC⟩ := recover ctx (args_map output actualParams)
    kpolyC kro cvPolyC cvO
  refine ⟨lowX,lowZ,⟨⟨ds,b',c',v',w',ctx,kb,kc,kv,kw,?_⟩⟩⟩
  apply (quantify_conv ds (Conv.arr _ _)).trans back
  · exact (Conv.arr instB (quantify_conv zs schemeC)).trans operatorEq
  · exact (Conv.arr (quantify_conv xs schemeB) instC).trans operandEq

end FrontierResearch.Lowering.ApplicationRows
