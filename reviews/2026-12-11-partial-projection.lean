import FrontierResearch.Lowering.SaturatedCalls
import FrontierResearch.Lowering.ConstructorSource

/-! A partial K returns a polymorphic function. A bare K can have a type
that even an unrestricted lookup of its usual declaration cannot supply. -/
namespace PartialProjectionReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open SaturatedCalls

private abbrev I := Term.identity
private abbrev K := Term.kestrel
private abbrev U := Rigid.unitTy
private abbrev W := ObserverVariable.W
private abbrev remaining := Ty.all .star (.arr (.var 0) U)
private abbrev alternative := Ty.arr U remaining
private abbrev body := Term.app (.var 0) I
private theorem uk (d : List Kind) : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

-- Generalization occurs between the two arrows.
private theorem value : F1.HasType [] [] K alternative :=
  .lam (uk []) (.gen (.lam (.var rfl) (.var (i := 1) rfl (uk [.star]))))

private theorem emptyWell : SubjectPreservation.WellFormed [] [] := by
  simp [SubjectPreservation.WellFormed]

private theorem partialValue : F1.HasType [] [] (Subject.inst body K) remaining :=
  .app value F1.polymorphicIdentity

example : allApplied 0 body = true := by decide
example : allApplied 0 (.app (.var 0) (.app (.var 0) I)) = true := by decide
example : allApplied 0 (.lam (.app (.var 1) (.var 0))) = true := by decide
example : allApplied 0 (.app (.var 0) (.var 0)) = false := by decide

example : F1.HasType [] [] (.app (.lam body) K) remaining :=
  (one_argument_iff .kestrel (b := body) (vs := []) (by decide) emptyWell).mpr partialValue

example : F1.HasType [] [] (Splice.apps (.app (.lam body) K) [I]) U := by
  apply (one_argument_iff .kestrel (b := body) (vs := [I]) (by decide) emptyWell).mpr
  exact .app (.inst partialValue (uk [])) F1.polymorphicIdentity

-- Even Fω lookup from W at this first-order type fails at a bare occurrence.
theorem bare_boundary :
    F1.HasType [] [] K alternative ∧ ¬ Omega.HasType [] [W] (.var 0) alternative := by
  refine ⟨value, ?_⟩
  intro lookup
  obtain ⟨_, _, _, codomain⟩ := ConstructorSource.read_operator
    (ks := [.star, .star]) (dom := .var 1) (cod := .arr (.var 0) (.var 1)) (by rfl) lookup
  exact NormalInversion.arrow_not_all codomain

-- The same bare redex succeeds when the binder can take another declaration.
example : F1.HasType [] [] (.app (.lam (.var 0)) K) alternative := by
  have kind := F1.Boundary.typing_is_proper value
  exact .app (.lam kind (.var rfl kind)) value

example : ∀ b vs, CriticalHead.Critical (Splice.apps (.app (.lam b) K) vs) → allApplied 0 b = false :=
  fun _ _ critical => critical_has_bare_use .kestrel critical

end PartialProjectionReview
