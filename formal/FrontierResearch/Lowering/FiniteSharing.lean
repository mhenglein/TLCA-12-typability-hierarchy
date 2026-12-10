import FrontierResearch.Lowering.BinderMaps
import FrontierResearch.Lowering.QuantifiedClients
import FrontierResearch.Lowering.ExactLookup
import FrontierResearch.Lowering.PolymorphicExpansion

/-! A finite-family proof for a supplier can be reused with independently
open callers and with higher-order parameters supplied by those callers. -/
namespace FrontierResearch.Lowering.FiniteSharing

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads BinderMaps

/-- One closed F₁ declaration of the same term serves the entire specified
finite family of actual lookups at the Fω declaration. -/
def Serves (supplier : Term) (a : Ty) : Prop :=
  ∀ {n : Nat} (t : Fin n → Ty), (∀ i, F1.HasKind [] (t i) .star) →
    (∀ i, HasType [] [a] (.var 0) (t i)) →
    ∃ p, F1.HasType [] [] supplier p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i)

/-- Equality of finite observations for a supplier. The reverse direction
embeds the same closed declaration and all its lookups into Fω. -/
theorem observations_iff (lower : ∀ {a}, HasType [] [] m a → Serves m a)
    (t : Fin n → Ty) (kt : ∀ i, F1.HasKind [] (t i) .star) :
    (∃ a, HasType [] [] m a ∧ ∀ i, HasType [] [a] (.var 0) (t i)) ↔
    (∃ p, F1.HasType [] [] m p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i)) := by
  constructor
  · rintro ⟨a,src,use⟩
    exact lower src t kt use
  · rintro ⟨p,prod,use⟩
    exact ⟨p,F1.Embedding.hasType_embed prod,fun i => F1.Embedding.hasType_embed (use i)⟩

/-- Close each exact request over its own variables, join the family once,
then reopen each request at its original variables. -/
theorem open_family (ka : HasKind [] a .star) (family : Serves m a)
    (ds : Fin n → List Kind) (ctx : ∀ i, F1.FirstContext (ds i)) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind (ds i) (t i) .star)
    (use : ∀ i, HasType (ds i) [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] m p ∧ ∀ i, F1.HasType (ds i) [p] (.var 0) (t i) := by
  obtain ⟨p,prod,calls⟩ := family (fun i => quantify (ds i) (t i))
    (fun i => quant_kind (ctx i) (by simpa using kt i)) (fun i => close_over ka (use i))
  have kp := F1.Boundary.typing_is_proper prod
  refine ⟨p,prod,fun i => (ExactLookup.variable_iff (ctx i) rfl (Shared.closed_kind kp) (kt i)).mp ?_⟩
  exact QuantifiedClients.open_at (F1.Embedding.hasKind_embed kp) (F1.Embedding.hasType_embed (calls i))

/-- A caller may specialize higher-order external parameters before using
the shared declaration. Quantifying those parameters gives a closed source. -/
theorem specialized_family (src : HasType outer [] m a) (family : Serves m (quantify outer a))
    (ds : Fin n → List Kind) (ctx : ∀ i, F1.FirstContext (ds i)) (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind (ds i) (t i) .star) (xs : Fin n → List Ty)
    (values : ∀ i, Arguments (ds i) outer (xs i))
    (use : ∀ i, HasType (ds i) [a.subst (prefixSub (xs i))] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] m p ∧ ∀ i, F1.HasType (ds i) [p] (.var 0) (t i) := by
  have closed : HasType [] [] m (quantify outer a) := by
    apply IdentityDomain.generalize_prefix_omega
    simpa using src
  apply open_family (LocalKinding.proper closed) family ds ctx t kt
  intro i
  have start := HasType.var (i := 0) (g := [quantify outer a]) (d := ds i) rfl
    (ProducersSyntax.omega_closed (LocalKinding.proper closed))
  exact SharedLookup.applyUse (LookupNormalForm.of_hasType (use i) rfl rfl) ((values i).apply start)

/-- A reduction may contract redexes anywhere if each contracted term
binder occurs exactly once. Lower at the endpoint, then restore the very
same declaration to the original unreduced supplier. -/
theorem along_linear_path (path : LinearExpansion.LinearSteps m v) (src : HasType [] [] m a)
    (atEnd : HasType [] [] v a → Serves v a) : Serves m a := by
  have endpoint := SpliceOmega.typing_steps src (by simp) (LinearExpansion.subject_steps_of_linear path)
  intro n t kt use
  obtain ⟨p,prod,calls⟩ := atEnd endpoint t kt use
  exact ⟨p,PolymorphicExpansion.reverse_steps path prod (by simp [SubjectPreservation.WellFormed]),calls⟩

end FrontierResearch.Lowering.FiniteSharing
