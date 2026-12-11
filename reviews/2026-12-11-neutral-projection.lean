import FrontierResearch.Lowering.BinderAwareInputs
import FrontierResearch.Lowering.NeutralUnaryBoundary

/-! A client of the public binder and projection theorems. The projection
premises are inhabited by a binary function, with only coordinate one changing.
A third call reverses its two inputs. -/
namespace FrontierResearch.Lowering.UnaryBoundaryClient
open Problem5 Problem5.Omega GenericInterfaceSelectors
open NeutralUnaryBoundary

private abbrev delta := [Rigid.high]
private def samples (d : Bool) (i : Fin 2) : Ty :=
  if i = 1 then target d else target false

private theorem samples_kind (d : Bool) (i : Fin 2) : HasKind delta (samples d i) .star := by
  unfold samples
  split <;> exact target_kind _

private theorem at_sample (d : Bool) :
    ProperCode.encode (StateTransition.vector_kind
      (F1.Embedding.hasKind_embed (projection_kind (d := delta) (1 : Fin 2))) (samples_kind d)) =
      .name (key d) 0 := by
  have c : Conv (applyVector (projection (1 : Fin 2)) (samples d)) (target d) := by
    simpa [samples] using selects_raw (1 : Fin 2) (samples d)
  exact ((ProperCode.encode_iff (StateTransition.vector_kind
    (F1.Embedding.hasKind_embed (projection_kind (d := delta) (1 : Fin 2))) (samples_kind d))
    (target_kind d)).mpr c).trans (target_code d)

private theorem targets_differ : ¬ Conv (target true) (target false) := by
  intro h
  have eq := (ProperCode.encode_iff (target_kind true) (target_kind false)).mpr h
  rw [target_code, target_code] at eq
  cases eq

/-- At the first sample both inputs coincide. At the second sample only slot
one can explain the output. The same slot works on every well-kinded vector. -/
theorem forces_second_coordinate :
    ∀ (w : Fin 2 → Ty), (∀ i, HasKind delta (w i) .star) →
      Conv (applyVector (projection (1 : Fin 2)) w) (w 1) := by
  obtain ⟨i,hi⟩ := projection_of_two_names
    (F1.Embedding.hasKind_embed (projection_kind (d := delta) (1 : Fin 2)))
    (samples_kind false) (samples_kind true)
    (by decide : key false ≠ key true) (at_sample false) (at_sample true)
  by_cases one : i = 1
  · simpa [one] using hi
  · have atSecond := hi (samples true) (samples_kind true)
    have conv := (selects_raw (1 : Fin 2) (samples true)).sym.trans atSecond
    exact False.elim (targets_differ (by simpa [samples,one] using conv))

example : Conv
    (applyVector (projection (1 : Fin 2)) (fun i : Fin 2 => if i = 0 then target true else target false))
    (target false) := by
  let v (i : Fin 2) := if i = 0 then target true else target false
  have kv (i : Fin 2) : HasKind delta (v i) .star := by
    unfold v
    split <;> exact target_kind _
  exact forces_second_coordinate v kv

/-- A fixed high ambient head may occur inside a proper operation. The open
first-order template still specializes literally when the queried F is nested. -/
example : (BinderAwareInputs.template 1 (fun _ => BinderAwareInputs.repeatedQuery)).subst
    (FiniteClients.prefixSub [BinderAwareInputs.highD,.var 0]) =
    BinderAwareInputs.specialize BinderAwareInputs.highD (.var 0)
      (fun _ : Fin 1 => BinderAwareInputs.repeatedQuery) :=
  BinderAwareInputs.specialize_eq _

example (e : Family delta) :
    ¬ (Conv (e.run false) (target false) ∧ Conv (e.run true) (target true)) :=
  no_family e

example : (∀ d, ∃ e : Family delta, Conv (e.run d) (target d)) ∧
    (∀ d, Conv (.app observer (UnaryBinderBoundary.input d)) (target d)) :=
  ⟨individual, direct⟩

end FrontierResearch.Lowering.UnaryBoundaryClient
