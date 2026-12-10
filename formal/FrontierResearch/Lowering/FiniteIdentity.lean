import FrontierResearch.Lowering.DirectFamilyRows
import FrontierResearch.Lowering.VectorFamilies

/-! Finite sharing for the raw identity. The unrestricted typing of the
supplier fixes one declaration. Each caller supplies its own actual lookup.
The single first-order replacement may depend on the finite family. -/
namespace FrontierResearch.Lowering.FiniteIdentity

open Problem5 Problem5.Omega FiniteClients DomainHeads OpenObservations BinderMaps

/-- A direct source serves all its actual closed first-order callers under a
single first-order identity declaration. The nonempty case derives the kinds
of both inner prefixes from one of the calls. -/
theorem direct_family (ka : HasKind [] a .star)
    (shape : Conv a (quantify outer (resultBody as rs b vs)))
    (values : Arguments (rs ++ outer) as vs) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind [] (t i) .star) (use : ∀ i, HasType [] [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  cases n with
  | zero => exact ⟨_,F1.polymorphicIdentity,fun i => i.elim0⟩
  | succ n =>
    have each (i : Fin (n+1)) := DirectFamilyRows.from_lookup ka shape values (use i) (kt i)
    let row i := Classical.choice (each i).2.2
    obtain ⟨p,prod,calls⟩ := VectorFamilies.join_rows as rs (each 0).1 (each 0).2.1
      (fun i => (row i).context) (fun i => (row i).body) (fun i => (row i).inputs)
      (fun i => (row i).first) (fun i => (row i).bodyKind) (fun i => (row i).inputKinds)
    exact ⟨p,prod,fun i => .conv (calls i) (ConversionReflection.reflect_conv
      (F1.Boundary.typing_is_proper (calls i)) (kt i) (row i).endpoint) (kt i)⟩

/-- For every closed Fω typing of λx.x and every finite family of closed
first-order demands that same declaration actually serves, one closed F₁
typing of λx.x serves the whole family at those exact demands. -/
theorem all_finite (src : HasType [] [] Term.identity a) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind [] (t i) .star) (use : ∀ i, HasType [] [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  obtain ⟨outer,as,rs,b,vs,_,values,cv⟩ := IdentityDirectForm.from_identity src
  exact direct_family (LocalKinding.proper src) cv values t kt use

/-- Each caller may keep a different open first-order kind context. Close
its request for the finite construction and reopen it at fresh variables. -/
theorem open_family (src : HasType [] [] Term.identity a)
    (ds : Fin n → List Kind) (ctx : ∀ i, F1.FirstContext (ds i)) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind (ds i) (t i) .star)
    (use : ∀ i, HasType (ds i) [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType (ds i) [p] (.var 0) (t i) := by
  obtain ⟨p,prod,calls⟩ := all_finite src (fun i => quantify (ds i) (t i))
    (fun i => quant_kind (ctx i) (by simpa using kt i)) (fun i => close_over (LocalKinding.proper src) (use i))
  have kp := F1.Boundary.typing_is_proper prod
  refine ⟨p,prod,fun i => (ExactLookup.variable_iff (ctx i) rfl (Shared.closed_kind kp) (kt i)).mp ?_⟩
  exact QuantifiedClients.open_at (F1.Embedding.hasKind_embed kp) (F1.Embedding.hasType_embed (calls i))

/-- The original identity declaration can depend on unrestricted external
constructors. Each caller supplies its own well-kinded values for all of them. -/
theorem specialized_family (src : HasType outer [] Term.identity a)
    (ds : Fin n → List Kind) (ctx : ∀ i, F1.FirstContext (ds i)) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind (ds i) (t i) .star) (xs : Fin n → List Ty)
    (values : ∀ i, Arguments (ds i) outer (xs i))
    (use : ∀ i, HasType (ds i) [a.subst (prefixSub (xs i))] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType (ds i) [p] (.var 0) (t i) := by
  have closed : HasType [] [] Term.identity (quantify outer a) := by
    apply IdentityDomain.generalize_prefix_omega
    simpa using src
  apply open_family closed ds ctx t kt
  intro i
  have start := HasType.var (i := 0) (g := [quantify outer a]) (d := ds i) rfl
    (ProducersSyntax.omega_closed (LocalKinding.proper closed))
  exact SharedLookup.applyUse (LookupNormalForm.of_hasType (use i) rfl rfl) ((values i).apply start)

/-- The supplier may be any unreduced, finite application tree of identities.
Re-use the exact equivalence in each calculus at its own declaration. -/
theorem tree_family (tree : ComputedInstances.ClosedTree) (src : HasType [] [] tree.term a)
    (t : Fin n → Ty) (kt : ∀ i, F1.HasKind [] (t i) .star)
    (use : ∀ i, HasType [] [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] tree.term p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  obtain ⟨p,prod,calls⟩ := all_finite ((ComputedInstances.closedTree_iff_identity_omega tree a).mp src) t kt use
  exact ⟨p,(ComputedInstances.closedTree_iff_identity_f1 tree p).mpr prod,calls⟩

end FrontierResearch.Lowering.FiniteIdentity
