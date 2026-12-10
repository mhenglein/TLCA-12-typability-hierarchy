import FrontierResearch.Lowering.FiniteApplication
import FrontierResearch.Lowering.ApplicationMiddle
import FrontierResearch.Lowering.ApplicationInversion
import FrontierResearch.Lowering.ApplicationDependency
import FrontierResearch.Lowering.ApplicationFactorization

namespace ExternalApplicationReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.OpenObservations
open FrontierResearch.Lowering.ApplicationForm
open FrontierResearch.Lowering.DomainHeads
open FrontierResearch.Lowering.SimultaneousInputs

private abbrev U : Ty := Rigid.unitTy
private abbrev A : Ty := ApplicationForm.body [] [] U U [] []

private theorem u_kind_f1 : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem a_kind_f1 : F1.HasKind d A .star := by
  dsimp [A, ApplicationForm.body]
  exact .arr (.arr u_kind_f1 u_kind_f1) (.arr u_kind_f1 u_kind_f1)


private abbrev PolyBody : Ty := ApplicationForm.body [] [] (.var 0) (.var 0) [] []
private abbrev PolyA : Ty := quantify [.star] PolyBody

private theorem poly_kind_omega : HasKind d PolyA .star := by
  dsimp [PolyA, PolyBody, quantify, ApplicationForm.body]
  exact .all (.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl)))

private theorem poly_kind_f1 : F1.HasKind d PolyA .star := by
  dsimp [PolyA, PolyBody, quantify, ApplicationForm.body]
  exact .all (.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl)))

private theorem poly_source : HasType [] [] (F1.Q010.numeral 1) PolyA := by
  have body : HasType [.star] [] (F1.Q010.numeral 1) PolyBody := by
    exact ApplicationForm.build (d := [.star]) (xs := []) (zs := [])
      (.var rfl) (.var rfl)
      (Arguments.nil (d := [.star])) (Arguments.nil (d := [.star]))
  exact .gen body

/- This second client changes both the caller context and the selected
   instantiation.  The existential supplier is still outside the forall over
   the two callers. -/
theorem external_open_distinct_callers :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      F1.HasType [] [p] (.var 0)
        (ApplicationForm.body [] [] U U [] []) ∧
      F1.HasType [.star] [p] (.var 0)
        (ApplicationForm.body [] [] (.var 0) (.var 0) [] []) := by
  let ds : Fin 2 → List Kind := Fin.cases [] (fun _ => [.star])
  let t : Fin 2 → Ty := Fin.cases
    (ApplicationForm.body [] [] U U [] [])
    (fun _ => ApplicationForm.body [] [] (.var 0) (.var 0) [] [])
  have ctx : ∀ i, F1.FirstContext (ds i) := by
    intro i
    exact Fin.cases trivial (fun _ => ⟨inferInstance, trivial⟩) i
  have kt : ∀ i, F1.HasKind (ds i) (t i) .star := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact a_kind_f1
    · intro _
      dsimp [t]
      exact .arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl))
  have use : ∀ i, HasType (ds i) [PolyA] (.var 0) (t i) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · have v : HasType [] [PolyA] (.var 0) PolyA :=
        .var rfl (poly_kind_omega (d := []))
      exact .inst v (F1.Embedding.hasKind_embed u_kind_f1)
    · intro _
      have v : HasType [.star] [PolyA] (.var 0) PolyA :=
        .var rfl (poly_kind_omega (d := [.star]))
      exact .inst v (.var rfl)
  obtain ⟨p, hp, calls⟩ := FiniteApplication.open_family
    (ka := LocalKinding.proper poly_source)
    (shape := Conv.refl)
    (input := Arguments.nil (d := [.star]))
    (output := Arguments.nil (d := [.star]))
    ds ctx t kt use
  exact ⟨p, hp, calls 0, calls 1⟩

open FrontierResearch.Lowering.ApplicationFactorization

-- A single P works across an arbitrary index type and different original
-- sources. Each caller keeps its own kind context and exact requested type.
theorem fixed_across_sources {ι : Type} (outer d : ι → List Kind) (D V R A source t : ι → Ty)
    (kD : ∀ i, HasKind (outer i) (D i) Rigid.unary)
    (kV : ∀ i, HasKind (outer i) (V i) Rigid.unary)
    (kR : ∀ i, HasKind (outer i) (R i) Rigid.unary)
    (kA : ∀ i, HasKind (outer i) (A i) .star)
    (ks : ∀ i, HasKind [] (source i) .star)
    (shape : ∀ i, Conv (quantify (outer i) (body (D i) (V i) (R i) (A i))) (source i))
    (ctx : ∀ i, F1.FirstContext (d i)) (kt : ∀ i, F1.HasKind (d i) (t i) .star)
    (lookup : ∀ i, HasType (d i) [source i] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      ∀ i, F1.HasType (d i) [p] (.var 0) (t i) := by
  refine ⟨declaration, supplier, ?_⟩
  intro i
  exact (uniform (kD i) (kV i) (kR i) (kA i) (ks i) (shape i)).2 (ctx i) (kt i) (lookup i)

end ExternalApplicationReview

#print axioms ExternalApplicationReview.external_open_distinct_callers
#print axioms ExternalApplicationReview.fixed_across_sources
