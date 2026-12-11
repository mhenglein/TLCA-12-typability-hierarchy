import FrontierResearch.Lowering.ProbeFamilies
import FrontierResearch.Lowering.FreeHeadConflict

namespace ProbeFamilyReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering ProbeFamilies ProbeSharing CriticalDemands DomainProbe
open FreeHeadConflict (Q padded)

example : Common 1 subject [] := by
  exact (pairwise (by decide)).mpr (by simp)

example : Common 1 subject [P,P] := by
  have kp := F1.Boundary.typing_is_proper positive
  refine ⟨P,positive,?_⟩
  intro t mem
  simp at mem
  exact mem ▸ F1.HasType.var (g := [P]) (i := 0) rfl kp

private theorem each : ∀ t ∈ [Q,Q,P], F1.HasType [] (context 1) subject t := by
  intro t mem
  simp at mem
  rcases mem with rfl | rfl <;> first | exact positive | exact padded

private theorem bad : ¬ Common 1 subject [Q,Q,P] := by
  intro h
  exact FreeHeadConflict.conflict.2.2 ((pairwise (by decide)).mp h P (by simp) Q (by simp))

-- The conflict returned by the theorem starts at the original first
-- member. The second Q cannot be the other witness, so it must be P.
theorem last_entry (prod : HasType d g subject p) (ok : ∀ t ∈ g, HasKind d t .star)
    (left : HasType e [p] (.var 0) Q) (right : HasType e' [p] (.var 0) P) : False := by
  obtain ⟨u,mem,r,s,a,b,ne⟩ := conflict (n := 1) (by decide) each bad
  simp at mem
  rcases mem with rfl | rfl
  · exact ne (unique a b)
  · exact incompatible a b ne prod ok left right

#print axioms last_entry
end ProbeFamilyReview
