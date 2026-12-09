import FrontierResearch.Lowering.LinearNormal
import FrontierResearch.Lowering.FiniteProducer
import FrontierResearch.Lowering.SchemeObservation
import FrontierResearch.Lowering.PointwiseSelfApplication
import FrontierResearch.Lowering.SharedIdentity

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
open SharedIdentity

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

/-! An arbitrary outer identity expansion may use its parameter many times.
Only the reduct after that one expansion must have a linear path. The shared
identity theorem reconstructs the original redex from the simple derivation of
the reduct, so this is strictly stronger than requiring the whole input term
to satisfy `LinearNormal.Linear`. -/
theorem lower_after_identity_expansion_independent {body nf : Term}
    (oe : Ordinary e)
    (he : HasKind (List.replicate n .star) e .star)
    (src : HasType [] [] (.app (.lam body) Term.identity) (independent n e))
    (path : LinearSteps (Subject.inst body Term.identity) nf)
    (hn : redexes nf = 0) :
    F1.HasType [] [] (.app (.lam body) Term.identity) (independent n e) := by
  have openedRedex : HasType (List.replicate n .star) []
      (.app (.lam body) Term.identity) e :=
    SchemeObservation.open_independent oe he src
  have betaPath : Subject.Steps (.app (.lam body) Term.identity)
      (Subject.inst body Term.identity) :=
    .cons (.beta body Term.identity) (.refl _)
  have openedReduct : HasType (List.replicate n .star) []
      (Subject.inst body Term.identity) e :=
    SpliceOmega.typing_steps openedRedex (by simp) betaPath
  have endpoint : HasType (List.replicate n .star) [] nf e :=
    SpliceOmega.typing_steps openedReduct (by simp)
      (subject_steps_of_linear path)
  have simpleEndpoint : Simple (List.replicate n .star) [] nf e :=
    NormalProducer.ordinary hn (by simp [OrdinaryCtx]) (by simp [ProperCtx]) endpoint oe
  have simpleReduct : Simple (List.replicate n .star) []
      (Subject.inst body Term.identity) e :=
    LinearExpansion.simple_linear_steps simpleEndpoint path
  have expanded : F1.HasType (List.replicate n .star) []
      (.app (.lam body) Term.identity) e :=
    SharedIdentity.identity_beta simpleReduct
  have firstCtx : F1.HasType (List.replicate n .star ++ []) []
      (.app (.lam body) Term.identity) e := by
    simpa using expanded
  simpa [SchemeObservation.independent] using
    (Finite.close_empty (n := n) (d := [])
      (m := .app (.lam body) Term.identity) (t := e) firstCtx)

theorem lower_after_identity_expansion {g : Fin n → Ty} {body nf : Term}
    (hk : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (mono : ∀ i, ForallFree (g i))
    (separate : ∀ i j, Conv (g i) (g j) → i = j)
    (oe : Ordinary e)
    (he : HasKind (List.replicate n .star) e .star)
    (src : HasType [] [] (.app (.lam body) Term.identity) (source g e))
    (path : LinearSteps (Subject.inst body Term.identity) nf)
    (hn : redexes nf = 0) :
    F1.HasType [] [] (.app (.lam body) Term.identity) (independent n e) := by
  have sourceIndependent : HasType [] [] (.app (.lam body) Term.identity)
      (independent n e) :=
    (FiniteProducer.closed_iff hk mono separate oe he).mp src
  exact lower_after_identity_expansion_independent oe he sourceIndependent path hn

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

/-! C050's published three-input witness has an erased outer identity
parameter. It is therefore not a `Linear` input, but its reduct is already
normal; the arbitrary-identity theorem still gives the exact independent F₁
scheme for the unchanged raw producer. -/
private def c050Body : Term := .lam (.lam (.lam (.var 2)))

private theorem c050_endpoint_normal :
    redexes (Subject.inst c050Body Term.identity) = 0 := by decide

private theorem c050_endpoint_path :
    LinearSteps (Subject.inst c050Body Term.identity)
      (Subject.inst c050Body Term.identity) := .refl _

private theorem firstOfThree_ordinary :
    Ordinary FiniteProducer.firstOfThree := by
  exact .arr .var (.arr .var (.arr .var .var))

private theorem firstOfThree_kind :
    HasKind (List.replicate 3 .star) FiniteProducer.firstOfThree .star := by
  exact .arr (.var rfl) (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))

theorem finiteProducer_test_first :
    F1.HasType [] [] FiniteProducer.testTerm
      (independent 3 FiniteProducer.firstOfThree) := by
  have sourceIndependent := FiniteProducer.test_independent
  have h := lower_after_identity_expansion_independent
    (n := 3) (e := FiniteProducer.firstOfThree) (body := c050Body)
    firstOfThree_ordinary firstOfThree_kind (by
      simpa [c050Body, FiniteProducer.testTerm] using sourceIndependent)
    c050_endpoint_path c050_endpoint_normal
  simpa [c050Body, FiniteProducer.testTerm] using h

theorem finiteProducer_test_control :
    redexes FiniteProducer.testTerm = 1 ∧
    HasType [] [] FiniteProducer.testTerm
      (source FiniteProducer.three FiniteProducer.firstOfThree) ∧
    F1.HasType [] [] FiniteProducer.testTerm
      (independent 3 FiniteProducer.firstOfThree) := by
  exact ⟨by decide, FiniteProducer.test_source, finiteProducer_test_first⟩

/-! The path condition counts occurrences only at contracted redexes.
The following normal term uses its parameter twice and has an F₁ typing.
This checks the separate, stronger predicate on every binder of a term. -/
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

/-- Here z occurs twice and the two type arguments are genuinely distinct.
Reducing the outer identity redex leaves (I I) K, which reaches K by two
once-used contractions. -/
def repeatedBody : Term := .app (.app (.var 0) (.var 0)) Term.kestrel

private theorem repeated_source :
    HasType [] [] (.app (.lam repeatedBody) Term.identity) (source twoInput twoExpr) := by
  let d : List Kind := [Finite.highKind]
  let result := twoExpr.subst (LocalColumns.atIndex (SchemeObservation.inputs twoInput))
  have kr : HasKind d result .star :=
    SchemeObservation.fill_kind two_expr_kind (SchemeObservation.inputs_kind two_kind)
  have ku : HasKind d Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
  have z : HasType d [Rigid.unitTy] (.var 0) Rigid.unitTy := .var rfl ku
  have zz : HasType d [Rigid.unitTy] (.app (.var 0) (.var 0)) Rigid.unitTy :=
    .app (.inst z ku) z
  have slot := SchemeObservation.inputs_kind two_kind
  have k : HasType d [Rigid.unitTy] Term.kestrel result :=
    .lam (slot 0) (.lam (slot 1) (.var rfl (slot 0)))
  have body : HasType d [Rigid.unitTy] repeatedBody result :=
    .app (.inst zz kr) k
  have ident : HasType d [] Term.identity Rigid.unitTy :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact .gen (.app (.lam ku body) ident)

theorem repeated_control :
    FixedOperator.occurrences 0 repeatedBody = 2 ∧
    HasType [] [] (.app (.lam repeatedBody) Term.identity) (source twoInput twoExpr) ∧
    F1.HasType [] [] (.app (.lam repeatedBody) Term.identity) (independent 2 twoExpr) := by
  refine ⟨rfl, repeated_source, ?_⟩
  apply lower_after_identity_expansion (nf := Term.kestrel) two_kind two_mono
    two_separate two_expr_ordinary two_expr_kind repeated_source
  · exact .cons (.left (.beta (.var 0) Term.identity rfl))
      (.cons (.beta (.var 0) Term.kestrel rfl) (.refl _))
  · rfl

end FrontierResearch.Lowering.ProducerExpansion
