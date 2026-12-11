import FrontierResearch.Lowering.BinaryLowering
import FrontierResearch.Lowering.IdentityClientTraces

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
  obtain ⟨p, typed, back, calls⟩ := BinaryLowering.uniform src
  have kp := F1.Boundary.typing_is_proper typed
  have ks := LocalKinding.proper src
  refine ⟨p,typed,back,?_⟩
  intro u path
  have supplier := PolymorphicExpansion.reverse_steps path typed (by simp [SubjectPreservation.WellFormed])
  refine ⟨supplier,?_⟩
  intro d g m t requests v covered ctx
  have actual := IdentityClientTraces.demands covered ks ctx rfl
  have body1 : F1.HasType d (p :: g) m t :=
    IdentityClientTraces.replay covered kp ctx rfl (fun {j b} ne h => by
      cases j with
      | zero => exact (ne rfl).elim
      | succ j => exact h) (fun r hr => calls trivial (actual r hr).1 (actual r hr).2)
  have lower : F1.HasType d g u p := IdentityClientTraces.closed_in supplier
  have backAt : HasType d [p] (.var 0) (quantify outer (body row)) := by
    simpa [ConversionCore.tyIdentity] using
      PointwiseSource.substitute_types (e := d) (s := Ty.var) back (by intro i k h; simp at h)
  have higher : HasType d g u (quantify outer (body row)) :=
    SharedLookup.applyUse (LookupNormalForm.of_hasType backAt rfl rfl) (F1.Embedding.hasType_embed lower)
  exact ⟨body1,.app (.lam (ProducersSyntax.omega_closed ks) v.typing) higher,
    .app (.lam (Shared.closed_kind kp) body1) lower⟩

end FrontierResearch.Lowering.BinaryPrograms
