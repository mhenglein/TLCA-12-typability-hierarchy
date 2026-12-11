import FrontierResearch.Lowering.FiniteMixedTrace
import FrontierResearch.Lowering.ComputedReplacementExample

/-!
Independent review of the published finite fresh-probe and computed-site
results at commit `87d0cf62c3c8e15af9f9476760813c14dc4c3227`.

This file tests a raw beta-redex together with a duplicate normalized input,
then reads the computed-client example through the public whole-program
theorem.  It is intentionally a separate client from the implementation.
-/

namespace FrontierResearch.Lowering.ReviewComputed

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal
open MonomorphicObservation MonomorphicPoint
open FiniteMixedMarks FiniteMixedInterpretation FiniteMixedTrace
open ComputedReplacementExample
open ReplacementConsumerExample

private abbrev rawRedex := MonomorphicObservation.internalRedex
private abbrev normalizedDuplicate := MonomorphicObservation.identityConstructor

private theorem rawRedex_kind : HasKind [] rawRedex Finite.unaryKind :=
  MonomorphicObservation.internalRedex_kind

private theorem duplicate_kind : HasKind [] normalizedDuplicate Finite.unaryKind :=
  MonomorphicObservation.identity_is_recognized.choose_spec.2.1

private theorem rawRedex_forallFree : ForallFree rawRedex := by
  simp [rawRedex, MonomorphicObservation.ForallFree,
    MonomorphicObservation.internalRedex]

private theorem duplicate_forallFree : ForallFree normalizedDuplicate := by
  simp [normalizedDuplicate, MonomorphicObservation.ForallFree,
    MonomorphicObservation.identityConstructor]

private def inputs : Fin 2 → Ty
  | 0 => rawRedex
  | 1 => normalizedDuplicate

private theorem inputs_kind (i : Fin 2) : HasKind [] (inputs i) Finite.unaryKind := by
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  rcases hi with hi | hi
  · have i0 : i = (0 : Fin 2) := Fin.ext hi
    subst i
    exact rawRedex_kind
  · have i1 : i = (1 : Fin 2) := Fin.ext hi
    subst i
    exact duplicate_kind

private theorem inputs_forallFree (i : Fin 2) : ForallFree (inputs i) := by
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  rcases hi with hi | hi
  · have i0 : i = (0 : Fin 2) := Fin.ext hi
    subst i
    exact rawRedex_forallFree
  · have i1 : i = (1 : Fin 2) := Fin.ext hi
    subst i
    exact duplicate_forallFree

private def prepared : Family := prepare inputs inputs_kind inputs_forallFree

/- The two raw spellings normalize to one row, while both remain valid source
   inputs.  This is the duplicate-row branch not used by the implementation. -/
theorem prepared_duplicate_row : prepared.trees = [Ty.var 0] := by
  native_decide

theorem prepared_raw_redex :
    ∃ (j : Nat) (t : Ty), prepared.trees[j]? = some t ∧
      Conv (inputs 0) (.abs .star t) := by
  exact prepared_fixed inputs inputs_kind inputs_forallFree 0

theorem prepared_duplicate_is_same_row :
    ∃ (j : Nat) (t : Ty), prepared.trees[j]? = some t ∧
      Conv (inputs 1) (.abs .star t) := by
  exact prepared_fixed inputs inputs_kind inputs_forallFree 1

/- The source producer uses the raw beta-redex at H.  It is a small passing
   trace for the same finite family and exercises the fresh-probe checker on
   the duplicate normalized row rather than only on a normal spelling. -/
private theorem identity_kind : F1.HasKind [] Conversion.identity Rigid.unary :=
  .abs (.var rfl)

private theorem raw_redex_omega_kind : HasKind [] rawRedex Rigid.unary :=
  MonomorphicObservation.internalRedex_kind

private theorem raw_redex_first_kind : F1.HasKind [] rawRedex Rigid.unary := by
  apply F1.HasKind.abs
  exact F1.HasKind.app (F1.HasKind.abs (.var rfl)) (.var rfl)

private theorem high_identity_kind :
    HasKind [Rigid.high] (.app (.var 0) rawRedex) .star :=
  .app (.var rfl) (ProducersSyntax.omega_closed
    (F1.Embedding.hasKind_embed raw_redex_first_kind))

private def sourceProducer :
    OmegaTrace.Trace [Rigid.high] [] Term.identity
      (.arr (.app (.var 0) rawRedex)
        (.app (.var 0) rawRedex)) :=
  .lam high_identity_kind (.var rfl high_identity_kind)

theorem source_probe_accepts :
    MixedProbe.check (FiniteMixedTrace.specification prepared []) [] sourceProducer = true := by
  native_decide

theorem source_has_one_shared_declaration :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      HasType [] [p] (.var 0)
        (OpenObservations.quantify [Rigid.high]
          (.arr (.app (.var 0) rawRedex)
            (.app (.var 0) rawRedex))) := by
  obtain ⟨p, hp, hb, _⟩ :=
    FiniteMixedTrace.supplier_and_clients (tail := []) prepared (ctx := trivial)
      sourceProducer
      source_probe_accepts
  exact ⟨p, hp, hb⟩

private abbrev computedResult : Ty :=
  instantiate
    (Ty.arr Rigid.unitTy
      (.arr (.app (.var 0) Conversion.identity) Rigid.unitTy))
    (Ty.abs Rigid.unary Representability.quantified)

/- The published computed client uses the actual forwarded high subject; its
   whole theorem is replayed here rather than merely reusing `nested_program`. -/
theorem nested_whole_readback :
    ExactLookup.Ordinary [] []
      (.app (.lam forwarded) Term.kestrel) computedResult := by
  exact ComputedReplacement.whole ReplacementConsumerExample.supplies.1
    ReplacementConsumerExample.supplies.2 nested
    computed_checks.2.2.1 (by simp)

theorem nonlinear_source_is_typed :
    HasType [] [ReplacementConsumerExample.original] duplicated computedResult := by
  simpa [computedResult] using (nonlinear.typing)

theorem nonlinear_reduces_to_z : Subject.Steps duplicated (.var 0) := by
  apply Subject.Steps.cons (.beta _ _)
  apply Subject.Steps.cons (.beta _ _)
  exact .cons (.beta _ _) (.refl _)

/- The general computed lookup theorem takes the intermediate endpoint `t` as
   an unrestricted Fω type.  Its only endpoint premise is the source typing
   `HasType d g m t`; there is no F₁ kind or typing premise for `t`. -/
theorem computed_lookup_statement_readback
    {d : List Kind} {g e : List Ty} {m : Term} {i : Nat}
    {p a t : Ty}
    (path : LinearExpansion.LinearSteps m (.var i))
    (wf : ∀ x ∈ g, HasKind d x .star)
    (kp : F1.HasKind [] p .star)
    (back : HasType [] [p] (.var 0) a)
    (old : g[i]? = some a)
    (fresh : e[i]? = some p)
    (use : HasType d g m t) :
    ExactLookup.Ordinary d e m t := by
  exact ComputedReplacement.computed_lookup path wf kp back old fresh use

/- A concrete call uses a genuinely higher-order proper endpoint.  The source
   declaration is the first-order identity scheme, but specializing it at a
   closed high-kind observation yields `highEndpoint`; the replay theorem
   accepts that endpoint without an F₁ kind argument. -/
private abbrev highInput : Ty :=
  .all Rigid.high (.app (.var 0) Conversion.identity)

private abbrev highEndpoint : Ty := .arr highInput highInput

private abbrev identityScheme : Ty :=
  .all .star (.arr (.var 0) (.var 0))

private theorem highInput_kind : HasKind [] highInput .star := by
  apply HasKind.all
  exact .app (.var rfl) (ProducersSyntax.omega_closed
    (F1.Embedding.hasKind_embed identity_kind))

theorem high_input_rejected_by_f1 : ¬ F1.HasKind [] highInput .star := by
  intro h
  cases h with
  | all body =>
      exact F1.not_firstKind_order_two (inferInstance : F1.FirstKind Rigid.high)

private theorem highEndpoint_kind : HasKind [] highEndpoint .star :=
  .arr highInput_kind highInput_kind

theorem high_endpoint_rejected_by_f1 : ¬ F1.HasKind [] highEndpoint .star := by
  intro h
  cases h with
  | arr left _ => exact high_input_rejected_by_f1 left

private theorem identityScheme_kind : F1.HasKind [] identityScheme .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem back_highEndpoint :
    HasType [] [identityScheme] (.var 0) highEndpoint := by
  exact .inst
    (.var (i := 0) (g := [identityScheme]) rfl
      (F1.Embedding.hasKind_embed identityScheme_kind)) highInput_kind

private theorem use_highEndpoint :
    HasType [] [highEndpoint] (.var 0) highEndpoint :=
  .var rfl highEndpoint_kind

theorem computed_lookup_accepts_high_endpoint :
    ExactLookup.Ordinary [] [identityScheme] (.var 0) highEndpoint := by
  apply computed_lookup_statement_readback
    (d := []) (g := [highEndpoint]) (e := [identityScheme])
    (m := .var 0) (i := 0) (p := identityScheme)
    (a := highEndpoint) (t := highEndpoint)
    (path := LinearExpansion.LinearSteps.refl (.var 0))
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact highEndpoint_kind
  · exact identityScheme_kind
  · exact back_highEndpoint
  · rfl
  · rfl
  · exact use_highEndpoint

end FrontierResearch.Lowering.ReviewComputed
