import FrontierResearch.Lowering.FixedConsumer

namespace FixedConsumerReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open FixedConsumer

example : FixedOperator.occurrences 0 twice = 2 ∧ SaturatedCalls.Mixed.onlyPassed 0 twice = true := by decide
example : FixedOperator.occurrences 0 mixed = 3 ∧ SaturatedCalls.Mixed.check 0 mixed = true ∧
    SaturatedCalls.Mixed.onlyPassed 0 mixed = false := by decide

-- Reconstruct the mixed reduct at U directly in the fixed term context.
private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kv : F1.HasKind [] V .star := .arr ku (.arr ku ku)
private theorem iU : F1.HasType [] [U,H] Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))
private theorem iV : F1.HasType [] [U,H] Term.identity V := .lam ku (.inst (.var rfl ku) ku)

example : F1.HasType [] [U,H] (Subject.inst mixed Term.identity) U := by
  have h : F1.HasType [] [U,H] (.var 1) H := .var rfl (.arr ku (.arr kv (.arr ku ku)))
  have y : F1.HasType [] [U,H] (.var 0) U := .var rfl ku
  exact .app (.app (.app h iU) iV) (.app (.inst iU ku) y)

-- Even changing the result or adding arbitrary higher kinds cannot rescue the frozen declarations.
example : ¬ ∃ d t, HasType d [U,H] (.app (.lam mixed) Term.identity) t := by
  rintro ⟨d,t,typed⟩
  exact mixed_rejected d t typed

example (d : List Kind) (t : Ty) : ¬ F1.HasType d [U,H] (.app (.lam twice) Term.identity) t :=
  fun typed => twice_rejected d t (F1.Embedding.hasType_embed typed)

-- The original raw terms have the same results with different declarations for h and y.
example : F1.HasType [] (CriticalDemands.context 2) (.app (.lam mixed) Term.identity) U :=
  uniform_originals.2

end FixedConsumerReview
