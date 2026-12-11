import FrontierResearch.Lowering.CriticalDemands
import FrontierResearch.Lowering.FiniteIdentity
import FrontierResearch.Lowering.FiniteProjection

/-! Link the marked requests at a whole call to finite sharing by its supplier. -/
namespace FrontierResearch.Lowering.CriticalAlignment

open Problem5 Problem5.Omega SingleRedex FixedOperator SubjectPreservation CriticalDemands

/-- One closed Fω declaration for this supplier serves every marked request. -/
def ClosedCommon (u : Term) (xs : List Ty) : Prop :=
  ∃ a, Omega.HasType [] [] u a ∧ ∀ t ∈ xs, Omega.HasType [] [a] (.var 0) t

private theorem into_context {u : Term} (h : F1.HasType [] [] u p) :
    F1.HasType [] (context n) u p := by
  simpa [Subject.rename_id] using typing_rename h id (g' := context n) (by simp)

private theorem source_of_common (closed : freeWidth u = 0) (h : Common n u xs) :
    ClosedCommon u xs := by
  obtain ⟨p,arg,use⟩ := h
  have cut := take_context arg (n := 0) (Nat.le_of_eq closed)
  exact ⟨p,F1.Embedding.hasType_embed (by simpa using cut),fun t ht => F1.Embedding.hasType_embed (use t ht)⟩

private theorem common_of_source
    (lower : ∀ {a}, Omega.HasType [] [] u a → FiniteSharing.Serves u a)
    (shared : ClosedCommon u xs) (each : ∀ t ∈ xs, F1.HasType [] (context n) u t) : Common n u xs := by
  obtain ⟨a,source,uses⟩ := shared
  obtain ⟨p,arg,calls⟩ := lower source xs.get
    (fun i => F1.Boundary.typing_is_proper (each _ (List.get_mem xs i)))
    (fun i => uses _ (List.get_mem xs i))
  refine ⟨p,into_context arg,?_⟩
  intro t ht
  obtain ⟨i,rfl⟩ := List.get_of_mem ht
  exact calls i

/-- For a closed supplier with finite-family lowering, the only remaining
condition is the existence of a reduct typing whose requests agree in Fω. -/
theorem iff_of_family (first : F1.FirstContext d) (closed : freeWidth u = 0)
    (lower : ∀ {a}, Omega.HasType [] [] u a → FiniteSharing.Serves u a) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t ↔
      ∃ xs, Reads n b u d vs t xs ∧ ClosedCommon u xs := by
  rw [CriticalDemands.original_iff first]
  constructor
  · rintro ⟨xs,read,shared⟩
    exact ⟨xs,read,source_of_common closed shared⟩
  · rintro ⟨xs,read,shared⟩
    exact ⟨xs,read,common_of_source lower shared (read.result first).2.1⟩

/-- Arbitrary bodies and trailing calls on the identity, at the exact result type. -/
theorem identity_iff (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t ↔
      ∃ xs, Reads n b Term.identity d vs t xs ∧ ClosedCommon Term.identity xs :=
  iff_of_family first rfl (fun {_} src {_} => FiniteIdentity.all_finite src)

/-- The same equivalence holds for the first projection. -/
theorem kestrel_iff (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.kestrel) vs) t ↔
      ∃ xs, Reads n b Term.kestrel d vs t xs ∧ ClosedCommon Term.kestrel xs :=
  iff_of_family first rfl (fun {_} src {_} => FiniteProjection.all_finite src)

end FrontierResearch.Lowering.CriticalAlignment
