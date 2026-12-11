import FrontierResearch.Lowering.FullProjectionCalls
import FrontierResearch.Lowering.PartialProjectionConflict

namespace ProjectionCallReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open PartialProjectionConflict

-- K has the fixed bare type. K I really does have the requested function type.
example : F1.HasType [] [] Term.kestrel bare ∧
    F1.HasType [] [] (.app Term.kestrel Term.identity) (.arr D D) := individual

-- The same witness p works for the bare request and for arbitrary full calls.
-- In the first full call the two arguments are distinct rigid type variables.
-- The partial call to this p fails even in the larger calculus.
example : ∃ p, F1.HasType [] [] Term.kestrel p ∧ CriticalDemands.Serves p bare ∧
    F1.HasType [.star,.star] [p,.var 0,.var 1]
      (.app (.app (.var 0) (.var 1)) (.var 2)) (.var 0) ∧
    F1.HasType [] [p] (.app (.app (.var 0) Term.identity) Term.identity) Rigid.unitTy ∧
    ¬ HasType [] [p] (.app (.var 0) Term.identity) (.arr D D) := by
  obtain ⟨p, prod, read, calls⟩ := FullProjectionCalls.one_bare (individual (d := []) (g := [])).1
  have kp := F1.Boundary.typing_is_proper prod
  have unit : F1.HasType [] [p] Term.identity Rigid.unitTy := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact ⟨p, prod, read,
    calls (.var rfl (Shared.closed_kind kp)) (.var rfl (.var rfl)) (.var rfl (.var rfl)),
    calls (.var rfl kp) unit unit,
    incompatible (F1.Embedding.hasType_embed prod) (F1.Embedding.hasType_embed read) rfl⟩

-- The known full call has a freshly generalized result. Its last rule is gen.
-- The use of K need not be the head typing's last rule.
example : ∃ p, F1.HasType [] [] Term.kestrel p ∧
    F1.HasType [] [p] (.app (.app (.var 0) Term.identity) Term.identity) (.all .star Rigid.unitTy) := by
  obtain ⟨p, prod, _, calls⟩ := FullProjectionCalls.one_bare (individual (d := []) (g := [])).1
  have kp := F1.Boundary.typing_is_proper prod
  have wf : SubjectPreservation.WellFormed [] [p] := by simpa [SubjectPreservation.WellFormed] using kp
  have ku : F1.HasKind [.star] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
  have original : F1.HasType [] [p] (.app (.app Term.kestrel Term.identity) Term.identity) (.all .star Rigid.unitTy) := by
    apply F1.HasType.gen
    have id : F1.HasType [.star] [p.rename Nat.succ] Term.identity Rigid.unitTy := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
    exact .app (.app (.lam ku (.lam ku (.var (i := 1) rfl ku))) id) id
  exact ⟨p, prod, calls.restore wf (.var rfl kp) original⟩

end ProjectionCallReview
