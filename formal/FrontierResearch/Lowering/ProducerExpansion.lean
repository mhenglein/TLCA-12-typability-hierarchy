import FrontierResearch.Lowering.LinearNormal
import FrontierResearch.Lowering.FiniteProducer
import FrontierResearch.Lowering.SchemeObservation
import FrontierResearch.Lowering.PointwiseSelfApplication

/-! Exact finite-producer lowering through a witnessed linear reduction.

`FiniteProducer.closed_iff` preserves the same raw subject while exchanging a
finite family of closed monomorphic inputs for independent proper variables.
This file adds the missing subject-side step: if a possibly non-normal
producer reaches a normal form through beta contractions whose binders are
used exactly once, open the normal endpoint at the ordinary prenex result,
pull its simple derivation backwards along that path, and close the result
quantifiers again. -/
namespace FrontierResearch.Lowering.ProducerExpansion

open Problem5 Problem5.Omega Subject SingleRedex
open LinearExpansion LinearNormal NormalProducer NormalSpine
open FiniteProducer SchemeObservation MonomorphicObservation ObserverPairs

private theorem subject_step_of_linear {m n : Term} :
    LinearStep m n → Subject.Step m n
  | .beta b v _ => .beta b v
  | .lam h => .lam (subject_step_of_linear h)
  | .left h => .left (subject_step_of_linear h)
  | .right h => .right (subject_step_of_linear h)

private theorem subject_steps_of_linear {m n : Term} :
    LinearSteps m n → Subject.Steps m n
  | .refl m => .refl m
  | .cons h hs => .cons (subject_step_of_linear h) (subject_steps_of_linear hs)

/-! The ordinary proof is made at the endpoint.  `Finite.close_empty` is the
F₁ closing step corresponding to `SchemeObservation.generalize_slots` in Fω. -/
theorem lower_after_linear_path {g : Fin n → Ty}
    (hk : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (mono : ∀ i, ForallFree (g i))
    (separate : ∀ i j, Conv (g i) (g j) → i = j)
    (oe : Ordinary e)
    (he : HasKind (List.replicate n .star) e .star)
    (src : HasType [] [] m (source g e))
    (path : LinearSteps m nf)
    (hn : redexes nf = 0) :
    F1.HasType [] [] m (independent n e) := by
  have endpointSource : HasType [] [] nf (source g e) :=
    SpliceOmega.typing_steps src (by simp) (subject_steps_of_linear path)
  have endpointIndependent : HasType [] [] nf (independent n e) :=
    (FiniteProducer.closed_iff (m := nf) hk mono separate oe he).mp endpointSource
  have opened : HasType (List.replicate n .star) [] nf e :=
    SchemeObservation.open_independent oe he endpointIndependent
  have simpleEndpoint : Simple (List.replicate n .star) [] nf e :=
    NormalProducer.ordinary hn (by simp [OrdinaryCtx]) (by simp [ProperCtx]) opened oe
  have simpleSource : Simple (List.replicate n .star) [] m e :=
    LinearExpansion.simple_linear_steps simpleEndpoint path
  have firstCtx : F1.HasType (List.replicate n .star ++ []) [] m e := by
    simpa using simpleSource.first
  simpa [SchemeObservation.independent] using
    (Finite.close_empty (n := n) (d := []) (m := m) (t := e) firstCtx)

/-! A concrete two-input family.  The first and second constructors are
closed, monomorphic, and syntactically different; the result expression keeps
the first input and ignores the second. -/
def twoInput (i : Fin 2) : Ty :=
  if i.val = 0 then
    .abs .star (.var 0)
  else
    .abs .star (.arr (.var 0) (.var 0))

def twoExpr : Ty := .arr (.var 0) (.arr (.var 1) (.var 0))

private theorem two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem two_kind (i : Fin 2) :
    HasKind [] (twoInput i) Finite.unaryKind := by
  rcases two_cases i with rfl | rfl
  · simp [twoInput]
    exact .abs (.var rfl)
  · simp [twoInput]
    exact .abs (.arr (.var rfl) (.var rfl))

private theorem two_mono (i : Fin 2) :
    ForallFree (twoInput i) := by
  rcases two_cases i with rfl | rfl <;>
    simp [twoInput, ForallFree]

private theorem two_normal (i : Fin 2) :
    ConversionNormal.BetaNormal (twoInput i) := by
  rcases two_cases i with rfl | rfl
  · exact .abs .var
  · exact .abs (.arr .var .var)

private theorem two_separate (i j : Fin 2) (h : Conv (twoInput i) (twoInput j)) :
    i = j := by
  have eq : twoInput i = twoInput j := same_normal (two_normal i) (two_normal j) h
  exact (by decide : ∀ i j : Fin 2, twoInput i = twoInput j → i = j) i j eq

private theorem two_expr_ordinary : Ordinary twoExpr := by
  exact .arr .var (.arr .var .var)

private theorem two_expr_kind :
    HasKind (List.replicate 2 .star) twoExpr .star := by
  exact .arr (.var rfl) (.arr (.var rfl) (.var rfl))

def normalProjection : Term := .lam (.lam (.var 1))

theorem normalProjection_source :
    HasType [] [] normalProjection (source twoInput twoExpr) := by
  let k := SchemeObservation.inputs_kind two_kind
  apply HasType.gen
  exact .lam (k 0) (.lam (k 1) (.var rfl (k 0)))

private theorem normalProjection_first :
    F1.HasType (List.replicate 2 .star) [] normalProjection twoExpr := by
  have k0 : F1.HasKind (List.replicate 2 .star) (.var 0) .star := .var rfl
  have k1 : F1.HasKind (List.replicate 2 .star) (.var 1) .star := .var rfl
  apply F1.HasType.lam k0
  apply F1.HasType.lam k1
  exact .var (i := 1) rfl k0

theorem normalProjection_independent :
    F1.HasType [] [] normalProjection (independent 2 twoExpr) := by
  have h : F1.HasType (List.replicate 2 .star ++ []) [] normalProjection twoExpr := by
    simpa using normalProjection_first
  simpa [SchemeObservation.independent] using
    (Finite.close_empty (n := 2) (d := []) (m := normalProjection) (t := twoExpr) h)

/-! The producer has a genuine term redex, but its binder is used exactly once.
The endpoint is the normal two-argument projection. -/
def expandedProducer : Term := .app Term.identity normalProjection

theorem expandedProducer_redexes : redexes expandedProducer = 1 := by decide

theorem expandedProducer_path :
    LinearSteps expandedProducer normalProjection := by
  exact .cons (.beta (.var 0) normalProjection (by decide)) (.refl _)

theorem expandedProducer_source :
    HasType [] [] expandedProducer (source twoInput twoExpr) := by
  have endpoint := normalProjection_source
  have ident : HasType [] [] Term.identity
      (.arr (source twoInput twoExpr) (source twoInput twoExpr)) := by
    exact HasType.inst Problem5.Omega.polymorphicIdentity (LocalKinding.proper endpoint)
  exact .app ident endpoint

theorem expandedProducer_first :
    F1.HasType [] [] expandedProducer (independent 2 twoExpr) := by
  exact lower_after_linear_path two_kind two_mono two_separate two_expr_ordinary
    two_expr_kind expandedProducer_source expandedProducer_path (by decide)

theorem expandedProducer_control :
    redexes expandedProducer = 1 ∧
    HasType [] [] expandedProducer (source twoInput twoExpr) ∧
    F1.HasType [] [] expandedProducer (independent 2 twoExpr) := by
  exact ⟨expandedProducer_redexes, expandedProducer_source, expandedProducer_first⟩

/-! Nonlinear binders are deliberately outside the path theorem.  The closed
self-application `δ` has a higher-order source type and an ordinary F₁ type,
but its binder occurs twice, so it is not a `LinearNormal.Linear` endpoint. -/
theorem nonlinear_boundary :
    ¬ Linear (PointwiseSelfApplication.delta) ∧
    HasType [] [] PointwiseSelfApplication.delta
      (.arr PointwiseSelfApplication.S PointwiseSelfApplication.S) ∧
    F1.HasType [] [] PointwiseSelfApplication.delta
      (.arr PointwiseSelfApplication.U PointwiseSelfApplication.U) := by
  exact ⟨by
      intro h
      simp [Linear, PointwiseSelfApplication.delta, FixedOperator.occurrences] at h,
    PointwiseSelfApplication.delta_source,
    PointwiseSelfApplication.delta_f1⟩

end FrontierResearch.Lowering.ProducerExpansion
