import FrontierResearch.Lowering.ConstantQueries
import FrontierResearch.Lowering.ProperEta

/-! Characterize exactly the source endpoints obtained by interpreting a
first-order S as the open family S X = H(λZ.X). Only a proper endpoint is
needed; two unsaturated unary constructors need not be β-convertible. -/
namespace FrontierResearch.Lowering.ConstantQueryImage
open Problem5 Problem5.Omega ConstantQueries

/-- The two interpretations compose to the identity up to β on every proper
F₁ type, however often or deeply it mentions the unary variable. -/
theorem round_trip (kb : F1.HasKind (Rigid.unary :: tail) b .star) :
    Conv ((b.subst backward).subst forward) b := by
  exact (composition b).trans (ProperEta.in_place kb)

theorem reflects (ka : F1.HasKind (Rigid.unary :: tail) a .star)
    (kb : F1.HasKind (Rigid.unary :: tail) b .star) :
    Conv (a.subst backward) (b.subst backward) ↔ Conv a b :=
  ⟨fun h => (round_trip ka).sym.trans ((Rigid.raw_sub h forward).trans (round_trip kb)),
   fun h => Rigid.raw_sub h backward⟩

/-- A source passes the executable endpoint test exactly when it belongs,
up to β, to the image of some proper first-order type. -/
theorem image_iff (ha : HasKind (Rigid.high :: tail) a .star) :
    EndpointRecovery.test ha (forward_valid tail) (backward_valid tail) = true ↔
      ∃ b, F1.HasKind (Rigid.unary :: tail) b .star ∧ Conv (b.subst backward) a := by
  rw [EndpointRecovery.test_iff]
  constructor
  · rintro ⟨b,kb,_,ret⟩
    exact ⟨b,kb,ret⟩
  · rintro ⟨b,kb,ret⟩
    exact ⟨b,kb,(Rigid.raw_sub ret.sym forward).trans (round_trip kb),ret⟩

/-- From any source supplier with first-order instantiation kinds, keep the
actual interface b under S before choosing any callers. -/
theorem uniform (ctx : F1.FirstContext tail) (src : OmegaTrace.Trace (Rigid.high :: tail) [] m a)
    (ordinary : LocalReduction.firstOnly src = true) (kb : F1.HasKind (Rigid.unary :: tail) b .star)
    (shape : Conv (b.subst backward) a) :
    let p := OpenObservations.quantify (Rigid.unary :: tail) b
    let original := OpenObservations.quantify (Rigid.high :: tail) a
    F1.HasType [] [] m p ∧ HasType [] [p] (.var 0) original ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [original] (.var 0) t → F1.HasType d [p] (.var 0) t :=
  EndpointRecovery.at_type src ordinary ⟨inferInstance,ctx⟩ (forward_valid tail)
    (backward_valid tail) kb ((Rigid.raw_sub shape.sym forward).trans (round_trip kb)) shape

end FrontierResearch.Lowering.ConstantQueryImage
