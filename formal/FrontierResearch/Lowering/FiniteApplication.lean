import FrontierResearch.Lowering.ApplicationRows
import FrontierResearch.Lowering.ApplicationFamilies
import FrontierResearch.Lowering.IdentityClientTraces

/-! Finite sharing for Church numeral one when the operator accepts an
instance of the operand, and the application's result is then instantiated. -/
namespace FrontierResearch.Lowering.FiniteApplication

open Problem5 Problem5.Omega OpenObservations DomainHeads BinderMaps

/-- Any finite family of actual first-order requests to one declaration
of the displayed form has one closed F₁ supplier. The original declaration,
outer parameters and both instantiation lists can use arbitrary orders. -/
theorem direct_family (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (ApplicationForm.body xs zs b c vs ws)))
    (input : Arguments outer xs vs) (output : Arguments outer zs ws) :
    FiniteSharing.Serves (F1.Q010.numeral 1) a := by
  intro n t kt use
  cases n with
  | zero =>
    have ku : F1.HasKind [] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
    have kf := F1.HasKind.arr ku ku
    exact ⟨_,.lam kf (.lam ku (.app (.var (i := 1) rfl kf) (.var (i := 0) rfl ku))),
      fun i => i.elim0⟩
  | succ n =>
    have each (i : Fin (n+1)) := ApplicationRows.from_lookup ka shape input output (use i) (kt i)
    let row i := Classical.choice (each i).2.2
    obtain ⟨p,prod,calls⟩ := ApplicationFamilies.join_rows xs zs (each 0).1 (each 0).2.1
      (fun i => (row i).context) (fun i => (row i).argumentBody) (fun i => (row i).resultBody)
      (fun i => (row i).before) (fun i => (row i).afterCall) (fun i => (row i).first)
      (fun i => (row i).argumentKind) (fun i => (row i).resultKind)
      (fun i => (row i).beforeKinds) (fun i => (row i).afterKinds)
    exact ⟨p,prod,fun i => .conv (calls i) (ConversionReflection.reflect_conv
      (F1.Boundary.typing_is_proper (calls i)) (kt i) (row i).endpoint) (kt i)⟩

/-- Each client can keep its free first-order variables. The closed
declaration is chosen just once for the whole family. -/
theorem open_family (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (ApplicationForm.body xs zs b c vs ws)))
    (input : Arguments outer xs vs) (output : Arguments outer zs ws)
    (ds : Fin n → List Kind) (ctx : ∀ i, F1.FirstContext (ds i)) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind (ds i) (t i) .star)
    (use : ∀ i, HasType (ds i) [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      ∀ i, F1.HasType (ds i) [p] (.var 0) (t i) :=
  FiniteSharing.open_family ka (fun {_} => direct_family ka shape input output) ds ctx t kt use

/-- The supplier itself may compute by contracting single-use binders. In
the client, the explicit trace condition accounts for every use of it. -/
theorem application (path : LinearExpansion.LinearSteps supplier (F1.Q010.numeral 1))
    (src : HasType [] [] supplier a)
    (shape : Conv a (quantify outer (ApplicationForm.body xs zs b c vs ws)))
    (input : Arguments outer xs vs) (output : Arguments outer zs ws)
    (v : OmegaTrace.Trace d (a :: g) m t) (cover : IdentityClientTraces.Covered 0 v requests)
    (ctx : F1.FirstContext d) :
    ∃ p, F1.HasType [] [] supplier p ∧ F1.HasType d (p :: g) m t ∧
      F1.HasType d g (.app (.lam m) supplier) t := by
  have ka := LocalKinding.proper src
  apply IdentityClientTraces.application_of_family ka _ v cover ctx
  intro n
  exact FiniteSharing.along_linear_path path src
    (fun _ {_} => direct_family ka shape input output)

end FrontierResearch.Lowering.FiniteApplication
