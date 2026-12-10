import FrontierResearch.Lowering.ConstructorRows
import FrontierResearch.Lowering.ConstructorFamily
import FrontierResearch.Lowering.ConstructorSource
import FrontierResearch.Lowering.IdentityClientTraces

/-! An original shared instantiation at f x can be preserved across a
finite family of exact requests to one closed Fω declaration. -/
namespace FrontierResearch.Lowering.FiniteConstructor

open Problem5 Problem5.Omega OpenObservations DomainHeads

/-- A single first-order declaration serves a finite family, when the closed
source declaration is given up to unrestricted conversion. -/
theorem direct_family (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (ConstructorForm.body ks dom cod vs)))
    (values : Arguments outer ks vs) : FiniteSharing.Serves (F1.Q010.numeral 1) a := by
  intro n t kt use
  cases n with
  | zero =>
    obtain ⟨p,h,_⟩ := ConstructorFamily.empty_family
    exact ⟨p,h,fun i => i.elim0⟩
  | succ n =>
    have each (i : Fin (n+1)) := ConstructorRows.from_lookup ka shape values (use i) (kt i)
    let row i := Classical.choice (each i).2
    obtain ⟨p,prod,calls⟩ := ConstructorFamily.join_rows ks (each 0).1
      (fun i => (row i).context) (fun i => (row i).domain) (fun i => (row i).result)
      (fun i => (row i).values) (fun i => (row i).first) (fun i => (row i).domainKind)
      (fun i => (row i).resultKind) (fun i => (row i).valueKinds)
    exact ⟨p,prod,fun i => .conv (calls i) (ConversionReflection.reflect_conv
      (F1.Boundary.typing_is_proper (calls i)) (kt i) (row i).endpoint) (kt i)⟩

/-- The first-order callers may each have their own free variables. -/
theorem open_family (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (ConstructorForm.body ks dom cod vs)))
    (values : Arguments outer ks vs)
    (ds : Fin n → List Kind) (ctx : ∀ i, F1.FirstContext (ds i)) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind (ds i) (t i) .star)
    (use : ∀ i, HasType (ds i) [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      ∀ i, F1.HasType (ds i) [p] (.var 0) (t i) :=
  FiniteSharing.open_family ka (fun {_} => direct_family ka shape values) ds ctx t kt use

/-- Here the given source proof alone supplies the common list. Its
four endpoint expressions and every kind in its declaration are unrestricted. -/
theorem of_arrow_source (h : HasType [] [] (F1.Q010.numeral 1)
    (quantify outer (.arr (quantify ks (.arr (.arr l r) (.arr s t))) (.arr (.arr p q) (.arr u v))))) :
    FiniteSharing.Serves (F1.Q010.numeral 1)
      (quantify outer (.arr (quantify ks (.arr (.arr l r) (.arr s t))) (.arr (.arr p q) (.arr u v)))) := by
  obtain ⟨vs,args,shape⟩ := ConstructorSource.factor h
  intro n
  exact direct_family (LocalKinding.proper h) shape args

/-- The supplier may still contain single-use redexes. The input client
trace records each marked use and supplies first-order rules elsewhere. -/
theorem application (path : LinearExpansion.LinearSteps supplier (F1.Q010.numeral 1))
    (src : HasType [] [] supplier a)
    (shape : Conv a (quantify outer (ConstructorForm.body ks dom cod vs)))
    (values : Arguments outer ks vs)
    (v : OmegaTrace.Trace d (a :: g) m t) (cover : IdentityClientTraces.Covered 0 v requests)
    (ctx : F1.FirstContext d) :
    ∃ p, F1.HasType [] [] supplier p ∧ F1.HasType d (p :: g) m t ∧
      F1.HasType d g (.app (.lam m) supplier) t := by
  have ka := LocalKinding.proper src
  apply IdentityClientTraces.application_of_family ka _ v cover ctx
  intro n
  exact FiniteSharing.along_linear_path path src (fun _ {_} => direct_family ka shape values)

end FrontierResearch.Lowering.FiniteConstructor
