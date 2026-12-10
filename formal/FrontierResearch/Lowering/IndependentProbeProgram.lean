import FrontierResearch.Lowering.IndependentProbeLowering
import FrontierResearch.Lowering.IndependentProbeExamples

/-! Positive and negative controls for the exact independently quantified source class. -/
namespace FrontierResearch.Lowering.IndependentProbeProgram
open Problem5 Problem5.Omega
open IndependentProbeExamples (scheme demand original caller demand_kind)
open ConstructorExamples (U V)
open IndependentProbes (source)

/-- The choice of declaration is made before the number or types of the uses. -/
theorem family : FiniteSharing.Serves (F1.Q010.numeral 1) scheme := by
  obtain ⟨choice,val,use⟩ := IndependentProbeLowering.three_fixed (outer := [Rigid.high]) original
  intro n t kt uses
  exact ⟨_,val,fun i => use trivial (kt i) (uses i)⟩

private abbrev computed := Term.app Term.identity (F1.Q010.numeral 1)
private abbrev client := IdentityClientTraces.twoUseBody
private abbrev target := Ty.arr (.arr (demand U) (.arr (demand V) V)) V

private theorem computed_source : HasType [] [] computed scheme := by
  have ka := LocalKinding.proper original
  exact .app (.lam ka (.var rfl ka)) original

private theorem source_uses : ∃ v : OmegaTrace.Trace [] [scheme] client target,
    IdentityClientTraces.Covered 0 v [demand U,demand V] := by
  have ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  have kv := F1.HasKind.arr ku ku
  exact IdentityClientTraces.two_uses (LocalKinding.proper original) (demand_kind ku)
    (demand_kind kv) kv (caller ku) (caller kv)

/-- The Fω derivation uses the high declaration, with both actual lookups. -/
theorem original_program : HasType [] [] (.app (.lam client) computed) target := by
  obtain ⟨v,_⟩ := source_uses
  exact .app (.lam (LocalKinding.proper original) v.typing) computed_source

/-- The same local declaration serves the two incomparable demands in
(λe.λk.k e e) (I E). All three judgments keep their actual raw subjects. -/
theorem whole_program : ∃ p, F1.HasType [] [] computed p ∧
    F1.HasType [] [p] client target ∧
    F1.HasType [] [] (.app (.lam client) computed) target := by
  have ka := LocalKinding.proper original
  have path : LinearExpansion.LinearSteps computed (F1.Q010.numeral 1) :=
    .cons (.beta (.var 0) _ (by decide)) (.refl _)
  obtain ⟨v,cover⟩ := source_uses
  apply IdentityClientTraces.application_of_family ka _ v cover trivial
  intro n
  exact FiniteSharing.along_linear_path path computed_source (fun _ {_} => family)

/-- Swapping U and V as operand probes permits an equal result. Requiring U→V
on the very same probes would force an impossible swap in either direction. -/
theorem swapped_results :
    HasType [] [] (F1.Q010.numeral 1) (source U V V U U V U U) ∧
    ¬ HasType [] [] (F1.Q010.numeral 1) (source U V V U U V U V) := by
  have ku : HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  have kv := HasKind.arr ku ku
  have sameKind := IndependentProbes.source_kind ku kv kv ku ku kv ku ku
  have diffKind := IndependentProbes.source_kind ku kv kv ku ku kv ku kv
  refine ⟨(IndependentProbeLowering.source_iff sameKind).mpr (.equalResult .refl),?_⟩
  intro bad
  cases (IndependentProbeLowering.source_iff diffKind).mp bad with
  | equalResult eq => exact NormalInversion.arrow_not_all eq.sym
  | operatorComposes _ kk l r _ _ => exact ConstructorInterpolation.no_closed_swap ⟨_,kk,l,r⟩
  | operandComposes _ kk l r _ _ => exact ConstructorInterpolation.no_closed_swap ⟨_,kk,r,l⟩

end FrontierResearch.Lowering.IndependentProbeProgram
