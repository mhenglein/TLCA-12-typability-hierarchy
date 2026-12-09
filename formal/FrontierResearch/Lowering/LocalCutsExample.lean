import FrontierResearch.Lowering.LocalCuts
import FrontierResearch.Lowering.LocalConflict

/-! Recover the exact source instance that defeated the one-variable rule.
Two casts hide the outer universal behind a genuine constructor redex. -/
namespace FrontierResearch.Lowering.LocalCutsExample

open Problem5 Problem5.Omega LocalKinding LocalTrace LocalProjection OmegaTrace
open LocalConflict LocalCuts

private abbrev scheme := Ty.all Rigid.high body
private abbrev mid := Ty.app (.abs .star scheme) Rigid.unitTy
private theorem sk : HasKind [] scheme .star := .all body_kind
private theorem mkind : HasKind [] mid .star :=
  .app (.abs (ProducersSyntax.omega_closed sk)) (.all (.arr (.var rfl) (.var rfl)))
private theorem contract : Conv mid scheme := by
  have c : Conv mid (instantiate scheme Rigid.unitTy) := .beta
  simpa only [instantiate, Shared.closed_omega_sub sk] using c

private abbrev obsk (n : Nat) : HasKind [Rigid.high] (.app (.var 0) (GrowingObservations.input n)) .star :=
  .app (.var rfl) (GrowingObservations.input_kind n)

private def premise : Trace [Rigid.high] [] Term.kestrel body :=
  .lam (obsk 0) (.lam (obsk 1) (.var rfl (obsk 0)))

private def hidden : Trace [] [] Term.kestrel scheme :=
  .conv (.conv (.gen premise) contract.sym mkind) contract sk

def castTrace : Trace [] [] Term.kestrel (instantiate body inspect) := .inst hidden inspect_kind

theorem cut_through_conversions : Ready castTrace :=
  .cut (.conv contract sk (.conv contract.sym mkind .gen)) inspect_kind
    (.lam _ (.lam _ (.var _ _)))

theorem recovered_conflict :
    accepts castTrace = false ∧ F1.HasType [] [] Term.kestrel result := by
  have f := lower_ready castTrace cut_through_conversions Env.nil
  rw [projected_result] at f
  exact ⟨LocalConflict.rejects, f⟩

end FrontierResearch.Lowering.LocalCutsExample
