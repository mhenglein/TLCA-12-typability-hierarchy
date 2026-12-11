import FrontierResearch.Lowering.PackedObservationFamily
import FrontierResearch.Lowering.PackedObservation

namespace ExternalPackedObservationAudit

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.PackedObservationFamily
open FrontierResearch.Lowering.PackedObservation
open FrontierResearch.Lowering.GenericInterfaceSelectors
open FrontierResearch.Lowering.UnaryProbe (idInput arrowInput)

-- A concrete positive-width instance supplied by the library.  The
-- existential witness has three pairwise non-convertible closed leaves,
-- all inhabited by the same closed identity, and a well-kinded high observer.
theorem width_three :
    ∃ ts : Targets,
      ts.types.length = 3 ∧
      ts.types.Pairwise (fun a b => ¬ Conv a b) ∧
      (∀ u ∈ ts.types, F1.HasType [] [] Term.identity u) ∧
      HasKind [] (observer ts) Rigid.high ∧
      (∃ d, F1.HasKind [] d (arrows ts.types.length .star) ∧
        ∀ f, Reads d ts.types.get ts f) ∧
      (∀ {n} (ps : Fin n → Ty) {d},
        HasKind [] d (arrows n .star) →
        Reads d ps ts idInput →
        Reads d ps ts arrowInput →
        3 ≤ n) := by
  obtain ⟨ts, len, apart, inh, obs⟩ := inhabited_targets 2
  obtain ⟨d, kd, run⟩ := (minimum_points ts apart).2
  refine ⟨ts, ?_, apart, inh, obs, ⟨d, kd, run⟩, ?_⟩
  · simpa using len
  · intro n ps d kd l r
    have h := (minimum_points ts apart).1 ps kd l r
    omega

-- The lower-bound quantifier really includes zero coordinates: a width-three
-- witness cannot be decoded from a Fin 0 tuple, even if one supplies a
-- well-kinded closed decoder hypothesis.
theorem width_three_no_zero :
    ∃ ts : Targets, ts.types.length = 3 ∧
      ¬ ∃ d, HasKind [] d (arrows 0 .star) ∧
        Reads d (fun i : Fin 0 => Fin.elim0 i) ts idInput ∧
        Reads d (fun i : Fin 0 => Fin.elim0 i) ts arrowInput := by
  obtain ⟨ts, len, apart, _, _⟩ := inhabited_targets 2
  refine ⟨ts, ?_, ?_⟩
  · simpa using len
  · rintro ⟨d, kd, l, r⟩
    have h := (minimum_points ts apart).1
      (fun i : Fin 0 => Fin.elim0 i) kd l r
    omega

-- Repeated universal leaves are a deliberate counterexample to dropping
-- Pairwise non-convertibility.  One stored U already covers both rows.
private def duplicate : Targets :=
  .cons .star (.arr (.var 0) (.var 0))
    (.last .star (.arr (.var 0) (.var 0)))

private def onePoint : Fin 1 → Ty := fun _ => Rigid.unitTy

private theorem duplicate_cover : Covers onePoint duplicate := by
  intro t mem
  have same : t = Rigid.unitTy := by
    simpa [duplicate, Targets.types, Rigid.unitTy] using mem
  exact ⟨0, same.symm ▸ .refl⟩

theorem duplicate_has_one_decoder :
    ∃ d, F1.HasKind [] d (arrows 1 .star) ∧
      Reads d onePoint duplicate idInput ∧
      Reads d onePoint duplicate arrowInput := by
  obtain ⟨d, kd, run⟩ :=
    all_of_cover (ps := onePoint) (ts := duplicate) duplicate_cover
  exact ⟨d, kd, run idInput, run arrowInput⟩

theorem duplicate_not_pairwise :
    ¬ duplicate.types.Pairwise (fun a b => ¬ Conv a b) := by
  intro h
  have bad := (List.pairwise_cons.mp h).1 _ (.head _)
  exact bad .refl

-- `minimum_points` deliberately does not assume the target metadata is
-- well-kinded or inhabited.  A singleton malformed target still receives
-- only its conditional lower bound; it cannot be used as the genuine
-- positive-width source witness supplied by `inhabited_targets`.
private def metadataOnly : Targets :=
  .last (.arr .star .star) (.var 0)

theorem metadata_only_conditional_lower :
    ∀ {n} (ps : Fin n → Ty) {d},
      HasKind [] d (arrows n .star) →
      Reads d ps metadataOnly idInput →
      Reads d ps metadataOnly arrowInput →
      metadataOnly.types.length ≤ n :=
  (minimum_points metadataOnly (by simp [metadataOnly, Targets.types])).1

-- The exact one-point packed obstruction is also imported and kernel-checked.
#check PackedObservation.packed_kind
#check PackedObservation.packed_observations
#check PackedObservation.no_single_packed_decoder
#print axioms PackedObservation.packed_kind
#print axioms PackedObservation.packed_observations
#print axioms PackedObservation.no_single_packed_decoder
#print axioms PackedObservationFamily.observer_kind
#print axioms PackedObservationFamily.observer_at
#print axioms PackedObservationFamily.all_of_cover
#print axioms PackedObservationFamily.two_rows_iff
#print axioms PackedObservationFamily.minimum_points
#print axioms PackedObservationFamily.inhabited_targets
#print axioms width_three
#print axioms duplicate_has_one_decoder
#print axioms metadata_only_conditional_lower

end ExternalPackedObservationAudit
