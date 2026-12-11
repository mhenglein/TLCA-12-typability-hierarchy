import FrontierResearch.Lowering.RepeatedPackedObservation

namespace ExternalRepeatedFamilyAudit

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.GenericInterfaceSelectors
open FrontierResearch.Lowering.PackedObservationFamily
open FrontierResearch.Lowering.RepeatedPackedObservation
open FrontierResearch.Lowering.UnaryProbe (idInput arrowInput)

private abbrev A : Ty := Rigid.unitTy
private abbrev B : Ty := Ty.all .star Rigid.unitTy

private def aab : Targets :=
  .cons .star (.arr (.var 0) (.var 0))
    (.cons .star (.arr (.var 0) (.var 0))
      (.last .star Rigid.unitTy))

private theorem normalA : ConversionNormal.BetaNormal A :=
  .all (.arr .var .var)

private theorem normalB : ConversionNormal.BetaNormal B :=
  .all (.all (.arr .var .var))

private theorem distinctAB : ¬ Conv A B := by
  intro eq
  exact (by decide : A ≠ B)
    (ObserverPairs.same_normal normalA normalB eq)

private theorem aab_types :
    aab.types = [A, A, B] := by
  rfl

-- Three concrete closed, first-order sample points are available.
private abbrev sample : Fin 3 → Ty
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => Ty.arr A A
  | ⟨2, _⟩ => B

private theorem kindA : F1.HasKind [] A .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem kindB : F1.HasKind [] B .star :=
  .all (.all (.arr (.var rfl) (.var rfl)))

private theorem sample_kind (i : Fin 3) : F1.HasKind [] (sample i) .star := by
  refine Fin.cases kindA ?_ i
  intro j
  refine Fin.cases (.arr kindA kindA) ?_ j
  intro k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  exact kindB

theorem three_rows_replay :
    (∃ d, HasKind [] d (arrows 3 .star) ∧
      Reads d sample aab idInput ∧
      Reads d sample aab arrowInput ∧
      Reads d sample aab rightBranchInput) ↔
    Covers sample aab :=
  three_rows_iff sample aab

-- The repeated target list [A,A,B] has an exact two-class representative
-- list [A,B].  The upper decoder is built from those actual target leaves.
private def representatives : List Ty := [A, B]

private theorem representatives_subset : representatives ⊆ aab.types := by
  intro t mem
  change t ∈ [A, A, B] at *
  simp [representatives] at mem ⊢
  rcases mem with rfl | rfl <;> simp

private theorem representatives_pairwise :
    representatives.Pairwise (fun a b => ¬ Conv a b) := by
  simpa [representatives] using distinctAB

private theorem representatives_cover : Covers representatives.get aab := by
  intro t mem
  change t ∈ [A, A, B] at mem
  simp at mem
  rcases mem with rfl | rfl
  · refine ⟨⟨0, by simp [representatives]⟩, ?_⟩
    change Conv A A
    exact .refl
  · refine ⟨⟨1, by simp [representatives]⟩, ?_⟩
    change Conv B B
    exact .refl

theorem minimum_with_repeats_replay :
    ∃ rs : List Ty, rs ⊆ aab.types ∧
      rs.Pairwise (fun a b => ¬ Conv a b) ∧ Covers rs.get aab ∧
      (∀ {n} (ps : Fin n → Ty) {d},
        HasKind [] d (arrows n .star) →
        Reads d ps aab idInput →
        Reads d ps aab arrowInput →
        Reads d ps aab rightBranchInput →
        rs.length ≤ n) ∧
      (∃ d, F1.HasKind [] d (arrows rs.length .star) ∧
        ∀ f, Reads d rs.get aab f) :=
  minimum_with_repeats aab

theorem canonical_exact_two :
    (∃ d, F1.HasKind [] d (arrows 2 .star) ∧
      ∀ f, Reads d representatives.get aab f) ∧
      (∀ {n} (ps : Fin n → Ty) {d},
        HasKind [] d (arrows n .star) →
        Reads d ps aab idInput →
        Reads d ps aab arrowInput →
        Reads d ps aab rightBranchInput →
        2 ≤ n) := by
  constructor
  · obtain ⟨d, kd, run⟩ :=
      all_of_cover (ps := representatives.get) (ts := aab) representatives_cover
    exact ⟨d, kd, run⟩
  · intro n ps d kd l r s
    have cover := (three_rows_iff ps aab).mp ⟨d, kd, l, r, s⟩
    obtain ⟨ia, ha⟩ := cover A (by
      change A ∈ [A, A, B]
      exact .head _)
    obtain ⟨ib, hb⟩ := cover B (by
      change B ∈ [A, A, B]
      exact .tail _ (.tail _ (.head _)))
    have different : ia ≠ ib := by
      intro same
      apply distinctAB
      exact ha.sym.trans (same ▸ hb)
    have different_values : ia.val ≠ ib.val := by
      intro same
      exact different (Fin.ext same)
    omega

-- Read back the worker's concrete theorem and its trusted kernel footprint.
#check RepeatedPackedObservation.typed_inputs
#check RepeatedPackedObservation.identity_decoder_two_rows
#check RepeatedPackedObservation.no_three_row_decoder
#check RepeatedPackedObservation.universal_storage_control
#print axioms RepeatedPackedObservation.typed_inputs
#print axioms RepeatedPackedObservation.identity_decoder_two_rows
#print axioms RepeatedPackedObservation.no_three_row_decoder
#print axioms RepeatedPackedObservation.universal_storage_control
#print axioms three_rows_iff
#print axioms minimum_with_repeats
#print axioms minimum_with_repeats_replay
#print axioms canonical_exact_two

end ExternalRepeatedFamilyAudit
