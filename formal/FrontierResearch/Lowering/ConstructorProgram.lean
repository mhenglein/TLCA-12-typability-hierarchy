import FrontierResearch.Lowering.FiniteConstructor
import FrontierResearch.Lowering.ConstructorExamples

/-! Two distinct demands on the same local E in an unreduced closed program. -/
namespace FrontierResearch.Lowering.ConstructorProgram

open Problem5 Problem5.Omega ConstructorExamples

/-- Instantiate the general theorem using only the actual source proof. -/
theorem family : FiniteSharing.Serves (F1.Q010.numeral 1) scheme := by
  intro n
  exact FiniteConstructor.of_arrow_source (outer := [Rigid.high]) (ks := [Rigid.unary]) source

private abbrev computed := Term.app Term.identity (F1.Q010.numeral 1)
private abbrev client := IdentityClientTraces.twoUseBody
private abbrev target := Ty.arr (.arr (demand U) (.arr (demand V) V)) V

/-- The two actual occurrences of e receive incomparable types in one
and the same derivation of (λe.λk.k e e) (I E). -/
theorem whole_program : ∃ p, F1.HasType [] [] computed p ∧
    F1.HasType [] [p] client target ∧
    F1.HasType [] [] (.app (.lam client) computed) target := by
  have ka := LocalKinding.proper source
  have cp : HasType [] [] computed scheme := .app (.lam ka (.var rfl ka)) source
  have path : LinearExpansion.LinearSteps computed (F1.Q010.numeral 1) :=
    .cons (.beta (.var 0) _ (by decide)) (.refl _)
  have ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  have kv := F1.HasKind.arr ku ku
  obtain ⟨v,cover⟩ := IdentityClientTraces.two_uses ka (ConstructorExamples.demand_kind ku)
    (ConstructorExamples.demand_kind kv) kv (caller ku) (caller kv)
  apply IdentityClientTraces.application_of_family ka _ v cover trivial
  intro n
  exact FiniteSharing.along_linear_path path cp (fun _ {_} => family)

end FrontierResearch.Lowering.ConstructorProgram
