import FrontierResearch.Lowering.IdentityClientTraces
import FrontierResearch.Lowering.ApplicationDependency

/-! Reinsert an inferred closed declaration in the original application. The
same declaration can serve any number of marked variable uses in the client. -/
namespace FrontierResearch.Lowering.UniformClients
open Problem5 Problem5.Omega

/-- Quantify the target result once. To recover the unrestricted declaration,
open the same variables and give them their original meanings. -/
theorem recover (context : F1.FirstContext e) (typed : F1.HasType e [] m b)
    (valid : LocalSubstitution.Valid e d sub) (ka : HasKind d a .star)
    (eq : Conv (b.subst sub) a) :
    HasType [] [OpenObservations.quantify e b] (.var 0) (OpenObservations.quantify d a) := by
  let p := OpenObservations.quantify e b
  have prod : F1.HasType [] [] m p := QuantifiedClients.close_supplier context typed
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper prod)
  have start : HasType [] [p] (.var 0) p := .var rfl kp
  have opened : HasType e [p] (.var 0) b := QuantifiedClients.open_at kp start
  have restored := PointwiseSource.substitute_types opened valid
  apply OpenObservations.close_over kp
  apply HasType.conv (b := a) _ eq ka
  simpa only [List.map_cons,List.map_nil,Shared.closed_omega_sub kp] using restored

/-- Once a supplier at p recovers its source declaration, any covered client
keeps its exact result. The client may use the shared binder zero or more times. -/
theorem whole (supplier : F1.HasType [] [] u p) (back : HasType [] [p] (.var 0) a)
    (v : OmegaTrace.Trace d (a :: g) m t) (covered : IdentityClientTraces.Covered 0 v requests)
    (ctx : F1.FirstContext d) :
    F1.HasType d (p :: g) m t ∧
      HasType d g (.app (.lam m) u) t ∧ F1.HasType d g (.app (.lam m) u) t := by
  have kp := F1.Boundary.typing_is_proper supplier
  have ks := LocalKinding.proper back
  have actual := IdentityClientTraces.demands covered ks ctx rfl
  obtain ⟨_,calls⟩ := ApplicationDependency.of_lookup supplier back
  have body : F1.HasType d (p :: g) m t :=
    IdentityClientTraces.replay covered kp ctx rfl (fun {j b} ne h => by
      cases j with
      | zero => exact (ne rfl).elim
      | succ j => exact h) (fun r hr => calls trivial (actual r hr).1 (actual r hr).2)
  have lower : F1.HasType d g u p := IdentityClientTraces.closed_in supplier
  have backAt : HasType d [p] (.var 0) a := by
    simpa [ConversionCore.tyIdentity] using
      PointwiseSource.substitute_types (e := d) (s := Ty.var) back (by intro i k h; simp at h)
  have higher : HasType d g u a :=
    SharedLookup.applyUse (LookupNormalForm.of_hasType backAt rfl rfl) (F1.Embedding.hasType_embed lower)
  exact ⟨body,.app (.lam (ProducersSyntax.omega_closed ks) v.typing) higher,
    .app (.lam (Shared.closed_kind kp) body) lower⟩

end FrontierResearch.Lowering.UniformClients
