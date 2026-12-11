import FrontierResearch.Lowering.BinaryLowering
import FrontierResearch.Lowering.UniformClients
import FrontierResearch.Lowering.FreeHeadLowering

/-! Use one closed declaration for every covered client of the binary source.
A single-use expansion may be selected after the declaration, as may the
client proof, its local contexts and the number of marked lookups. -/
namespace FrontierResearch.Lowering.BinaryPrograms

open Problem5 Problem5.Omega OpenObservations BinaryRepresentations

/-- Choose the declaration before both the raw supplier and the entire client.
The two final judgments type the same unreduced application at the same type. -/
theorem uniform_programs {row : Fin 14 → Ty} {outer : List Kind}
    (src : HasType [] [] (F1.Q010.numeral 1) (quantify outer (body row))) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [p] (.var 0) (quantify outer (body row)) ∧
      ∀ {u}, LinearExpansion.LinearSteps u (F1.Q010.numeral 1) →
        F1.HasType [] [] u p ∧
        ∀ {d g m t requests},
          (v : OmegaTrace.Trace d (quantify outer (body row) :: g) m t) →
          IdentityClientTraces.Covered 0 v requests → F1.FirstContext d →
          F1.HasType d (p :: g) m t ∧
          HasType d g (.app (.lam m) u) t ∧ F1.HasType d g (.app (.lam m) u) t := by
  obtain ⟨p,typed,back,_⟩ := BinaryLowering.uniform src
  refine ⟨p,typed,back,?_⟩
  intro u path
  have supplier := PolymorphicExpansion.reverse_steps path typed (by simp [SubjectPreservation.WellFormed])
  exact ⟨supplier,fun v cover ctx => UniformClients.whole supplier back v cover ctx⟩

private theorem admissible_of_first (v : OmegaTrace.Trace d g m t)
    (only : LocalReduction.firstOnly v = true) (i : Nat) :
    FreeHeadLowering.admissible i v = true := by
  induction v generalizing i with
  | var => rfl
  | lam _ _ ih => exact ih only (i+1)
  | app _ _ l r =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp only
    exact Bool.and_eq_true_iff.mpr ⟨l a i,r b i⟩
  | gen _ ih => exact ih only i
  | inst _ _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp only
    exact Bool.and_eq_true_iff.mpr ⟨ih a i,Bool.or_eq_true_iff.mpr (.inl b)⟩
  | conv _ _ _ ih => exact ih only i

/-- The full program has the exact same result in a well-formed first-order
environment, even if the source lists unused higher-order declarations. -/
theorem well_formed_program {row : Fin 14 → Ty} {outer : List Kind}
    (src : HasType [] [] (F1.Q010.numeral 1) (quantify outer (body row)))
    (path : LinearExpansion.LinearSteps u (F1.Q010.numeral 1))
    (v : OmegaTrace.Trace d (quantify outer (body row) :: g) m t)
    (covered : IdentityClientTraces.Covered 0 v requests) (ctx : F1.FirstContext d) :
    ∃ env, (∀ a ∈ env, F1.HasKind d a .star) ∧ F1.HasType d env (.app (.lam m) u) t := by
  obtain ⟨_,_,_,every⟩ := uniform_programs src
  have low := ((every path).2 v covered ctx).2.2
  obtain ⟨tr,only⟩ := LocalReduction.embed low
  refine ⟨FreeHeadLowering.context 0 g,?_,FreeHeadLowering.exact_result tr
    (admissible_of_first tr only 0) ctx (F1.Boundary.typing_is_proper low)⟩
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .all (.var rfl)

end FrontierResearch.Lowering.BinaryPrograms
