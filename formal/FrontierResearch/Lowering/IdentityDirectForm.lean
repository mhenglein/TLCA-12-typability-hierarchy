import FrontierResearch.Lowering.BinderMaps

/-! Read the shared identity declaration directly from an arbitrary Fω
derivation for λx.x. The two inner prefixes may initially have any kinds. -/
namespace FrontierResearch.Lowering.IdentityDirectForm

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open FiniteClients OpenObservations DomainHeads BinderMaps

private theorem renamed_terminal (nb : BetaNormal b) (stop : IdentityDomain.NoUniversal b)
    (r : Nat → Nat) : IdentityDomain.NoUniversal (b.rename r) := by
  intro q u cv
  obtain ⟨z,left,right⟩ := convJoin cv
  obtain rfl := normalStarEq (normalRename nb r) left
  obtain ⟨c,shape,_⟩ := TraceLowering.star_all right
  cases b with
  | all k t => exact stop k t .refl
  | var | arr | app | abs => cases shape

/-- Every closed declaration of the raw identity has a direct form. Its
result body is obtained by simultaneously instantiating the argument body
under the result's fresh variables. The outer context can have any kinds. -/
theorem from_identity (src : HasType [] [] Term.identity a) :
    ∃ outer as rs b vs, HasKind (as ++ outer) b .star ∧
      Arguments (rs ++ outer) as vs ∧ Conv a (quantify outer (resultBody as rs b vs)) := by
  let ka := LocalKinding.proper src
  let nf := key ka
  have kn := LocalKinding.key_kind ka
  obtain ⟨outer,core,shape,kc,nc,stop⟩ := IdentityDomainClass.strip kn nf.property.1
  simp only [List.append_nil] at kc
  have opened := open_prefix (shape ▸ HasType.conv src nf.property.2 kn)
  rcases NormalInversion.lambda_normal_shape opened nc with ⟨dom,res,rfl⟩ | ⟨q,u,rfl⟩
  · cases nc with
    | arr nd nr =>
      obtain ⟨as,b,eqd,kb,nb,terminalB⟩ := IdentityDomainClass.strip (LocalTrace.left kc) nd
      obtain ⟨rs,r,eqr,kr,_,terminalR⟩ := IdentityDomainClass.strip (LocalTrace.right kc) nr
      subst dom
      subst res
      have body := IdentityLookup.body_lookup opened (by simp) (LocalTrace.left kc) (LocalTrace.right kc)
      have under := IdentityDomainPrefix.open_under (qs := rs) body
      change HasType (rs ++ outer) [renameDepth rs.length (quantify as b)] (.var 0) r at under
      have lifted := shiftPast_omega (rs := rs) kb
      rw [shifted_quantify] at under
      have one := (TerminalInputs.terminal_iff (BinderMaps.quant_omega lifted) Conv.refl lifted
        (normalRename nb _) (renamed_terminal nb terminalB _) kr terminalR).mp under
      obtain ⟨vs,args,matchResult⟩ := one
      refine ⟨outer,as,rs,b,vs,kb,args, nf.property.2.trans ?_⟩
      rw [shape]
      exact quantify_conv outer (.arr .refl (quantify_conv rs matchResult.sym))
  · exact (stop q u .refl).elim

/-- Conversely, the argument variable can be instantiated at the recorded
inputs after the result variables are opened. Closing both prefixes gives
an actual typing of the same raw identity. -/
theorem build (kb : HasKind (as ++ d) b .star) (args : Arguments (rs ++ d) as vs) :
    HasType d [] Term.identity (resultBody as rs b vs) := by
  apply HasType.lam (quant_omega kb)
  apply IdentityDomain.generalize_prefix_omega
  change HasType (rs ++ d) [renameDepth rs.length (quantify as b)] (.var 0) _
  rw [shifted_quantify]
  exact args.apply (.var rfl (quant_omega (shiftPast_omega kb)))

/-- Exact characterization of all closed Fω types inhabited by λx.x. -/
theorem declaration_iff (ka : HasKind [] a .star) :
    HasType [] [] Term.identity a ↔
    ∃ outer as rs b vs, HasKind (as ++ outer) b .star ∧
      Arguments (rs ++ outer) as vs ∧ Conv a (quantify outer (resultBody as rs b vs)) := by
  refine ⟨from_identity, ?_⟩
  rintro ⟨outer,as,rs,b,vs,kb,args,cv⟩
  apply HasType.conv _ cv.sym ka
  apply IdentityDomain.generalize_prefix_omega (d := []) (g := [])
  simpa using build kb args

end FrontierResearch.Lowering.IdentityDirectForm
