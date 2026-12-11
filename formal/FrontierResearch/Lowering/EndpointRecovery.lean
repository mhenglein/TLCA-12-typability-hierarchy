import FrontierResearch.Lowering.UniformClients
import FrontierResearch.Lowering.Representability

/-! Transfer a producer by two type substitutions. Only its result must survive
the trip back. Its intermediate types may use constructors of arbitrary order. -/
namespace FrontierResearch.Lowering.EndpointRecovery
open Problem5 Problem5.Omega OmegaTrace

/-- The canonical proper type after the forward substitution. -/
def result (ka : HasKind d a .star) (forward : LocalSubstitution.Valid d e f) : Ty :=
  (ConversionKeys.key (LocalKinding.kind_subst ka forward)).val

theorem result_kind (ka : HasKind d a .star) (forward : LocalSubstitution.Valid d e f) :
    HasKind e (result ka forward) .star :=
  LocalKinding.key_kind (LocalKinding.kind_subst ka forward)

/-- A source test for the two chosen substitutions. -/
def test (ka : HasKind d a .star) (forward : LocalSubstitution.Valid d e f)
    (back : LocalSubstitution.Valid e d s) : Bool :=
  decide (Representability.inferKind e (result ka forward) = some .star ∧
    (ConversionKeys.key (LocalKinding.kind_subst (result_kind ka forward) back)).val =
      (ConversionKeys.key ka).val)

theorem test_iff (ka : HasKind d a .star) (forward : LocalSubstitution.Valid d e f)
    (back : LocalSubstitution.Valid e d s) :
    test ka forward back = true ↔
      ∃ b, F1.HasKind e b .star ∧ Conv (a.subst f) b ∧ Conv (b.subst s) a := by
  simp only [test,decide_eq_true_eq,Representability.infer_iff,ConversionKeys.key_eq_iff]
  have cv := (ConversionKeys.key (LocalKinding.kind_subst ka forward)).property.2
  constructor
  · rintro ⟨hk,eq⟩
    exact ⟨_,hk,cv,eq⟩
  · rintro ⟨b,kb,fb,ba⟩
    have agree := cv.sym.trans fb
    have kinds := (F1.conv_wellKinded (ConversionReflection.key_in_f1 kb)).2
    have same := (ConversionKeys.key_eq_iff (LocalKinding.kind_subst ka forward)
      (F1.Embedding.hasKind_embed kb)).mpr fb
    refine ⟨?_,(Rigid.raw_sub agree s).trans ba⟩
    unfold result
    rw [same]
    exact kinds

/-- If only instantiation kinds are ordinary, an endpoint round trip suffices.
The target declaration is computed from the forward result before any client. -/
theorem uniform (v : Trace d [] m a) (ordinary : LocalReduction.firstOnly v = true)
    (context : F1.FirstContext e) (forward : LocalSubstitution.Valid d e f)
    (back : LocalSubstitution.Valid e d s)
    (ok : test (LocalKinding.proper v.typing) forward back = true) :
    let p := OpenObservations.quantify e (result (LocalKinding.proper v.typing) forward)
    F1.HasType [] [] m p ∧ HasType [] [p] (.var 0) (OpenObservations.quantify d a) ∧
      ∀ {z t}, F1.FirstContext z → F1.HasKind z t .star →
        HasType z [OpenObservations.quantify d a] (.var 0) t → F1.HasType z [p] (.var 0) t := by
  have ha := LocalKinding.proper v.typing
  let b := result ha forward
  obtain ⟨kb,restore⟩ := of_decide_eq_true ok
  have k : F1.HasKind e b .star := Representability.infer_iff.mp kb
  obtain ⟨tr,only⟩ := LocalReduction.substitute v ordinary forward
  have cv := (ConversionKeys.key (LocalKinding.kind_subst ha forward)).property.2
  have ord : ExactLookup.Ordinary e [] m b :=
    ⟨.conv tr cv (F1.Embedding.hasKind_embed k),only⟩
  have low := ord.exact_typing context (by simp [SubjectPreservation.WellFormed]) k
  have prod := QuantifiedClients.close_supplier context low
  have recover := UniformClients.recover context low back ha ((ConversionKeys.key_eq_iff _ _).mp restore)
  exact ⟨prod,recover,(ApplicationDependency.of_lookup prod recover).2⟩

end FrontierResearch.Lowering.EndpointRecovery
