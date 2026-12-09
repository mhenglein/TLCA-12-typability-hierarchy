import FrontierResearch.Lowering.Producers

/-! Examples of high introduction under live assumptions, followed by ordinary
application of the produced term. All examples name the original Curry terms. -/
namespace FrontierResearch.Lowering.ProducersExamples

open Problem5 Problem5.Omega
open ProducersSyntax Producers

/-- Observe H only at the unary identity function I. -/
abbrev atIdentity : Binder :=
  ⟨Rigid.high, 1, fun _ => .arg Conversion.identity
    (F1.Embedding.hasKind_embed Conversion.identity_kind) .done⟩

def unitCode : Code w := .all scalar (.arr (.var (.here 0)) (.var (.here 0)))
def scheme : Code w := .all atIdentity (.arr (.var (.here 0)) (.var (.here 0)))

/-- The issue's first test, λu. u (λx.x). The fresh gen is performed in
the context containing u. -/
def basic : Term := .lam (.app (.var 0) Term.identity)

theorem basic_derivation :
    Deriv (w := []) [] basic (.arr (.arr scheme unitCode) unitCode) := by
  apply Deriv.lam
  refine .app (.var rfl) (.gen ?_)
  exact .lam (.var rfl)

/-- Unlike the basic test, the producer λx.q x uses an outer assumption.
In the source q is instantiated at H I; the target instantiates it at X. -/
theorem live_producer {ctx : List (Code w)} (look : ctx[j]? = some unitCode) :
    Deriv ctx (.lam (.app (.var (j + 1)) (.var 0))) scheme := by
  apply Deriv.gen
  apply Deriv.lam
  let x : Code (atIdentity :: w) := .var (.here 0)
  have q : Deriv (x :: ctx.map (Code.rename (Column.there (b := atIdentity))))
      (.var (j + 1)) unitCode := by
    apply Deriv.var
    simp only [List.getElem?_cons_succ, List.getElem?_map, look]
    rfl
  exact .app (.inst q (ordinary x)) (.var rfl)

/-- Q015's rejected component has source type ∀K.K I → K I. Recursively
encoding that scheme produces ∀X.X → X in the target. -/
def nestedInstance : Instance w atIdentity where
  fn := Representability.highFunction
  kind := by
    apply omega_closed
    exact .abs (.all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))))
  output := fun _ => scheme
  agrees := fun _ => .beta

theorem structural_component :
    Conv Representability.component ((scheme (w := [])).realize .source) ∧
    (scheme (w := [])).realize .target = Rigid.unitTy ∧
    ¬ ∃ r, F1.HasKind [] r .star ∧ Conv Representability.component r :=
  ⟨.beta, rfl, Representability.no_component_representative⟩

/-- λq u. (λp. (u p) p) (λx. q x). The live producer is built once. The
consumer passes p whole twice and instantiates the computed result u p. -/
def interacting : Term := .lam (.lam
  (.app (.lam (.app (.app (.var 1) (.var 0)) (.var 0))) (.lam (.app (.var 2) (.var 0)))))

def interface : Code [] := .arr unitCode (.arr (.arr scheme scheme) scheme)

theorem interacting_derivation : Deriv [] interacting interface := by
  apply Deriv.lam
  apply Deriv.lam
  refine Deriv.app (a := scheme) (.lam ?_) (live_producer (j := 1) rfl)
  have p : Deriv (w := []) [scheme, .arr scheme scheme, unitCode] (.var 0) scheme := .var rfl
  have returned : Deriv (w := []) [scheme, .arr scheme scheme, unitCode]
      (.app (.var 1) (.var 0)) scheme := .app (.var rfl) p
  exact .app (.inst returned nestedInstance) p

theorem interacting_typings :
    HasType [] [] interacting (.arr Rigid.unitTy
      (.arr (.arr Representability.quantified Representability.quantified) Representability.quantified)) ∧
    F1.HasType [] [] interacting (.arr Rigid.unitTy (.arr (.arr Rigid.unitTy Rigid.unitTy) Rigid.unitTy)) :=
  interacting_derivation.both

/-- A producer can preserve a real choice between two different arguments.
The outer q is used at the rigid fresh component while forming the scheme. -/
def chooseCode (b : Binder) (j : Fin b.count) : Code w :=
  .all b (.arr (.var (.here j)) (.arr (.var (.here j)) (.var (.here j))))

def selectorProducer : Term := .lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0)))

theorem produces_selector : Deriv (w := []) [chooseCode scalar 0] selectorProducer (chooseCode atIdentity 0) := by
  apply Deriv.gen
  apply Deriv.lam
  apply Deriv.lam
  let x : Code [atIdentity] := .var (.here 0)
  have q : Deriv [x,x,chooseCode scalar 0] (.var 2) (chooseCode scalar 0) := .var rfl
  exact .app (.app (.inst q (ordinary x)) (.var rfl)) (.var rfl)

theorem selector_inputs :
    Deriv (w := []) [] Term.kestrel (chooseCode scalar 0) ∧
    Deriv (w := []) [] (.lam (.lam (.var 0))) (chooseCode scalar 0) :=
  ⟨.gen (.lam (.lam (.var rfl))), .gen (.lam (.lam (.var rfl)))⟩

/-- Observe both I and the unary constructor D z = z → z. -/
abbrev twoInputs : Binder :=
  ⟨Rigid.high, 2, fun i => if i.val = 0 then
    .arg FiniteClients.observationZero (F1.Embedding.hasKind_embed (FiniteClients.observationZero_kind [])) .done
  else
    .arg FiniteClients.observationOne (F1.Embedding.hasKind_embed (FiniteClients.observationOne_kind [])) .done⟩

def twoInputScheme : Code w :=
  let x : Code (twoInputs :: w) := .var (.here 0)
  let y : Code (twoInputs :: w) := .var (.here 1)
  .all twoInputs (.arr x (.arr y (.arr (.arr x (.arr y x)) x)))

/-- λx y k. k (q x) (q y). The single live q is instantiated at each
distinct observation while the two-column declaration is produced. -/
def twoInputProducer : Term :=
  .lam (.lam (.lam (.app (.app (.var 0) (.app (.var 3) (.var 2)))
    (.app (.var 3) (.var 1)))))

theorem live_two_columns : Deriv (w := []) [unitCode] twoInputProducer twoInputScheme := by
  apply Deriv.gen
  apply Deriv.lam
  apply Deriv.lam
  apply Deriv.lam
  let x : Code [twoInputs] := .var (.here 0)
  let y : Code [twoInputs] := .var (.here 1)
  have q : Deriv [.arr x (.arr y x), y, x, unitCode] (.var 3) unitCode := .var rfl
  exact .app (.app (.var rfl) (.app (.inst q (ordinary x)) (.var rfl)))
    (.app (.inst q (ordinary y)) (.var rfl))

/-- A vacuous high binder adds no target quantifier. The old term
assumption remains usable through introduction on both sides. -/
theorem empty_table_under_assumption :
    ∃ s : Code [], s.realize .source = .all Rigid.high Rigid.unitTy ∧
      s.realize .target = Rigid.unitTy ∧ Deriv [unitCode] (.var 0) s := by
  let unused : Binder := ⟨Rigid.high, 0, Fin.elim0⟩
  exact ⟨.all unused unitCode, rfl, rfl, .gen (.var rfl)⟩

end FrontierResearch.Lowering.ProducersExamples
