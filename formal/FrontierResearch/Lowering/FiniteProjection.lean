import FrontierResearch.Lowering.ProjectionSource
import FrontierResearch.Lowering.ProjectionRows
import FrontierResearch.Lowering.ProjectionFamilies
import FrontierResearch.Lowering.IdentityClientTraces

/-! Exact finite sharing for the first projection K = λx.λy.x, including
a quantified discarded argument and different open contexts at each use. -/
namespace FrontierResearch.Lowering.FiniteProjection

open Problem5 Problem5.Omega OpenObservations FiniteClients DomainHeads BinderMaps

/-- A source in the two-arrow form can serve its finite family through one
first-order declaration. The empty family imposes no kind bounds. -/
theorem direct_family (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (ProjectionForm.body as ms rs b e vs)))
    (values : Arguments ((rs ++ ms) ++ outer) as vs) : FiniteSharing.Serves Term.kestrel a := by
  intro n t kt use
  cases n with
  | zero =>
    have ku : F1.HasKind [] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
    exact ⟨_,.lam ku (.lam ku (.var (i := 1) rfl ku)),fun i => i.elim0⟩
  | succ n =>
    have each (i : Fin (n+1)) := ProjectionRows.from_lookup ka
      shape values (use i) (kt i)
    let row i := Classical.choice (each i).2.2.2
    obtain ⟨p,prod,calls⟩ := ProjectionFamilies.join_rows as ms rs
      (each 0).1 (each 0).2.1 (each 0).2.2.1
      (fun i => (row i).context) (fun i => (row i).retained) (fun i => (row i).discarded)
      (fun i => (row i).inputs) (fun i => (row i).first) (fun i => (row i).retainedKind)
      (fun i => (row i).discardedKind) (fun i => (row i).inputKinds)
    exact ⟨p,prod,fun i => .conv (calls i) (ConversionReflection.reflect_conv
      (F1.Boundary.typing_is_proper (calls i)) (kt i) (row i).endpoint) (kt i)⟩

/-- One closed first-order declaration of K serves every exact first-order
request in a finite family coming from the same arbitrary Fω declaration. -/
theorem all_finite (src : HasType [] [] Term.kestrel a) : FiniteSharing.Serves Term.kestrel a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,values,shape⟩ := ProjectionSource.from_kestrel src
  exact fun {_} => direct_family (LocalKinding.proper src) shape values

/-- Fω and F₁ realize exactly the same finite families of first-order
observations of the first projection. -/
theorem observations_iff (t : Fin n → Ty) (kt : ∀ i, F1.HasKind [] (t i) .star) :
    (∃ a, HasType [] [] Term.kestrel a ∧ ∀ i, HasType [] [a] (.var 0) (t i)) ↔
    (∃ p, F1.HasType [] [] Term.kestrel p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i)) :=
  FiniteSharing.observations_iff (fun {_} src {_} => all_finite src) t kt

/-- The closed declaration still works if each caller keeps different free
first-order type variables. -/
theorem open_family (src : HasType [] [] Term.kestrel a)
    (ds : Fin n → List Kind) (ctx : ∀ i, F1.FirstContext (ds i)) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind (ds i) (t i) .star)
    (use : ∀ i, HasType (ds i) [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.kestrel p ∧ ∀ i, F1.HasType (ds i) [p] (.var 0) (t i) :=
  FiniteSharing.open_family (LocalKinding.proper src) (fun {_} => all_finite src) ds ctx t kt use

/-- Each caller can assign different constructors to free source parameters
whose kinds may have any order. -/
theorem specialized_family (src : HasType outer [] Term.kestrel a)
    (ds : Fin n → List Kind) (ctx : ∀ i, F1.FirstContext (ds i)) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind (ds i) (t i) .star) (xs : Fin n → List Ty)
    (values : ∀ i, Arguments (ds i) outer (xs i))
    (use : ∀ i, HasType (ds i) [a.subst (prefixSub (xs i))] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.kestrel p ∧ ∀ i, F1.HasType (ds i) [p] (.var 0) (t i) := by
  apply FiniteSharing.specialized_family src _ ds ctx t kt xs values use
  intro n
  apply all_finite
  apply IdentityDomain.generalize_prefix_omega
  simpa using src

/-- The same result applies to the original unreduced supplier if a path to
K contracts only binders used exactly once. -/
theorem after_linear_path (path : LinearExpansion.LinearSteps supplier Term.kestrel)
    (src : HasType [] [] supplier a) : FiniteSharing.Serves supplier a :=
  FiniteSharing.along_linear_path path src (fun atK {_} => all_finite atK)

/-- Retype the complete original application. The client trace supplies the
finite requests, and must satisfy the first-order conditions outside them. -/
theorem application (path : LinearExpansion.LinearSteps supplier Term.kestrel)
    (src : HasType [] [] supplier a) (v : OmegaTrace.Trace d (a :: g) m t)
    (cover : IdentityClientTraces.Covered 0 v requests) (ctx : F1.FirstContext d) :
    ∃ p, F1.HasType [] [] supplier p ∧ F1.HasType d (p :: g) m t ∧
      F1.HasType d g (.app (.lam m) supplier) t :=
  IdentityClientTraces.application_of_family (LocalKinding.proper src)
    (fun {_} => after_linear_path path src) v cover ctx

end FrontierResearch.Lowering.FiniteProjection
