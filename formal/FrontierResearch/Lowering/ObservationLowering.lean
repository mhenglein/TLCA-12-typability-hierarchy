import FrontierResearch.Lowering.RigidAtoms
import FrontierResearch.Lowering.ObservationBody
import FrontierResearch.Lowering.ProducerExpansion

/-! The closed source type chooses one declaration for the normal supplier
and all first-order variable clients. A witnessed linear path also suffices. -/
namespace FrontierResearch.Lowering.ObservationLowering

open Problem5 Problem5.Omega ConversionNormal ConversionKeys LocalColumns
open OpenObservations ObservationBody NormalProducer NormalSpine SingleRedex

/-- Opening the source retains the actual variable-headed leaves. Their
rigidity and separation yield a simple typing over the computed proper slots. -/
theorem simple_body (kb : HasKind d b .star) (nb : BetaNormal b) (ok : allowed b = true)
    (source : HasType d [] m b) (hn : redexes m = 0) :
    Simple (List.replicate (atoms b).length .star) [] m (pattern (atoms b) b) := by
  have info := atom_info kb nb ok
  have spec := pattern_spec b
  apply RigidAtoms.lower (d := d) (Γ := []) (atoms b).get (fun i => (info i).2.1)
    (fun i => (info i).1) (fun i => (info i).2.2) (atoms_separate kb nb ok)
    (by simp [OrdinaryCtx]) (by simp [ProperCtx]) spec.1 spec.2.1 _ hn
  change HasType d [] m ((pattern (atoms b) b).subst (atIndex (atoms b).get))
  rwa [spec.2.2]

/-- Each contraction on the given path must use its binder exactly once.
The returned F₁ typing is for the original term, including its redexes. -/
theorem supplier_after_linear (ka : HasKind [] a .star) (hit : candidate ka = some p)
    (source : HasType [] [] m a) (steps : LinearExpansion.LinearSteps m nf) (hn : redexes nf = 0) :
    F1.HasType [] [] m p := by
  let n := key ka
  let b := (peel [] n.val).2
  have info := peel_spec (LocalKinding.key_kind ka) n.property.1
  change (if allowed b then some (scheme b) else none) = some p at hit
  split at hit
  next ok =>
    cases hit
    have endSource := SpliceOmega.typing_steps source (by simp) (LinearExpansion.subject_steps_of_linear steps)
    have wrapped : HasType [] [] nf (quantify (peel [] n.val).1 b) := by
      rw [info.2.2]
      exact .conv endSource n.property.2 (LocalKinding.key_kind ka)
    have simple := simple_body info.1 info.2.1 ok (open_prefix wrapped) hn
    have original := LinearExpansion.simple_linear_steps simple steps
    apply Finite.close_empty (n := (atoms b).length)
    simpa using original.first
  next => cases hit

theorem supplier (ka : HasKind [] a .star) (hit : candidate ka = some p)
    (source : HasType [] [] m a) (hn : redexes m = 0) : F1.HasType [] [] m p :=
  supplier_after_linear ka hit source (.refl m) hn

/-- Compute P once from A. The same closed subject supplies P and any
number of clients can use P at their own exact first-order results. -/
theorem shared (ka : HasKind [] a .star) (hit : candidate ka = some p)
    (source : HasType [] [] m a) (hn : redexes m = 0) :
    F1.HasType [] [] m p ∧ ∀ {d : List Kind} {t : Ty}, F1.FirstContext d →
      F1.HasKind d t .star → HasType d [a] (.var 0) t → F1.HasType d [p] (.var 0) t := by
  obtain ⟨kp, use⟩ := recovers ka hit
  refine ⟨supplier ka hit source hn, ?_⟩
  intro d t ctx kt demand
  exact (ExactLookup.variable_iff (i := 0) ctx rfl (Shared.closed_kind kp) kt).mp
    (replace_from_closed (F1.Embedding.hasKind_embed kp) use demand)

end FrontierResearch.Lowering.ObservationLowering
