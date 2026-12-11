import FrontierResearch.Lowering.FixedCallDomain
import FrontierResearch.Lowering.ArrowRequests
import FrontierResearch.Lowering.BinderMaps

/-! Keep all input choices under an existing universal prefix. A trace to
an outer variable makes it possible to quantify just the result. -/
namespace FrontierResearch.Lowering.QuantifiedCallResult
open Problem5 Problem5.Omega Subject ConversionCore ConversionNormal
open CriticalDemands OpenObservations

/-- Preserve the input family under the old binders. Add a fresh proper
result inside those binders so that each new call can choose it. -/
abbrev scheme (qs : List Kind) (a : Ty) : Ty := quantify qs (FixedCallDomain.scheme a)

private theorem scheme_kind (ka : F1.HasKind qs a .star) :
    F1.HasKind qs (FixedCallDomain.scheme a) .star :=
  .all (.arr (F1.Boundary.kind_rename ka (fun look => look)) (.var rfl))

/-- Recover the whole old declaration from a single lookup of the new one. -/
theorem recover (first : F1.FirstContext qs) (ka : F1.HasKind qs a .star)
    (ks : F1.HasKind qs s .star) : Serves (scheme qs a) (quantify qs (.arr a s)) := by
  have kbody := scheme_kind ka
  have kp : F1.HasKind [] (scheme qs a) .star :=
    BinderMaps.quant_kind first (by simpa only [List.append_nil] using kbody)
  have lookup : F1.HasType qs [scheme qs a] (.var 0) (scheme qs a) :=
    .var rfl (Shared.closed_kind kp)
  have opened := QuantifiedClients.specialize_prefix first kbody Ty.var
    (fun _ _ h _ => F1.HasKind.var h) lookup
  rw [tyIdentity] at opened
  exact QuantifiedClients.close_lookup first kp (FixedCallDomain.at_result opened ks)

/-- Use any instances of the original prefix and choose the output
independently in the caller's kind context. -/
theorem at_result (first : F1.FirstContext qs) (ka : F1.HasKind qs a .star)
    (decl : F1.HasType d g f (scheme qs a)) (env : Nat → Ty)
    (values : ∀ i k, qs[i]? = some k → F1.FirstKind k → F1.HasKind d (env i) k)
    (kt : F1.HasKind d t .star) : F1.HasType d g f (.arr (a.subst env) t) := by
  have opened := QuantifiedClients.specialize_prefix first (scheme_kind ka) env values decl
  have eq : (FixedCallDomain.scheme a).subst env = FixedCallDomain.scheme (a.subst env) := by
    simp only [FixedCallDomain.scheme, Ty.subst, liftSub, tySR, tyRS]
  exact FixedCallDomain.at_result (eq ▸ opened) kt

/-- A literal lambda with a traced body keeps its old input family at one
declaration. Its free term variables all have the closed type ∀X.X. -/
theorem strengthen (path : HeadResultPath.FreePath 1 b)
    (source : F1.HasType [] (context n) (.lam b) (quantify qs (.arr a s))) :
    F1.HasType [] (context n) (.lam b) (scheme qs a) ∧
      ∀ t, Serves (quantify qs (.arr a s)) t → Serves (scheme qs a) t := by
  have oldKind := F1.Boundary.typing_is_proper source
  obtain ⟨first,karrow⟩ := ArrowRequests.f1_quantify_inv qs oldKind
  simp only [List.append_nil] at karrow
  obtain ⟨ka,ks⟩ : F1.HasKind qs a .star ∧ F1.HasKind qs s .star := by
    cases karrow with | arr left right => exact ⟨left,right⟩
  refine ⟨?_, fun _ use => serves_trans oldKind (recover first ka ks) use⟩
  have raised := CriticalHead.empty_to_kinds (d := .star :: qs) source
  have opened := QuantifiedClients.specialize_prefix first karrow (fun i => Ty.var (Nat.succ i))
    (fun _ _ h _ => F1.HasKind.var (by simpa using h)) raised
  rw [substVarRename] at opened
  obtain ⟨p,_,body,domain,_⟩ := F1Abstraction.arrow_view opened
  have fresh : F1.HasKind (.star :: qs) (.var 0) .star := .var rfl
  have restored : F1.HasType (.star :: qs) (p :: context n) b (.var 0) :=
    HeadResultPath.FreePath.retype (pre := [p]) path body fresh
  have rebuilt : F1.HasType (.star :: qs) (context n) (.lam b) (.arr (a.rename Nat.succ) (.var 0)) :=
    .conv (.lam (F1.conv_wellKinded domain).2 restored)
      (F1.Conv.arr domain.sym (.refl fresh)) (.arr (F1.conv_wellKinded domain).1 fresh)
  apply close_request first
  apply F1.HasType.gen
  simpa only [context, List.map_replicate, FreeHeadLowering.bottom, Ty.rename, upRen] using rebuilt

/-- Independent input and output types are impossible for any term that
reduces to the identity, even in the unrestricted source system. -/
theorem no_identity (typed : HasType d g u UniformArrowOperand.scheme)
    (wf : ∀ a ∈ g, HasKind d a .star) (path : Steps u Term.identity) : False := by
  have hi := SpliceOmega.typing_steps typed wf path
  have op := NormalInversion.lambda_all (NormalInversion.lambda_all hi)
  obtain ⟨_,_,body,domain,cod⟩ := NormalInversion.arrow_lambda op
  obtain ⟨_,reach⟩ := NormalSpine.atomic_head body (.var (i := 0)) rfl domain
  have clash : Ty.var 1 = Ty.var 0 := (reach.conv cod).exact_type .var .var
  cases clash

end FrontierResearch.Lowering.QuantifiedCallResult
