import FrontierResearch.Lowering.CallCompatibleIdentity
import FrontierResearch.Lowering.FiniteProjection

/-! The first projection can preserve a chosen bare type and every actual
fully applied call, including when the two arguments have different types. -/
namespace FrontierResearch.Lowering.FullProjectionCalls

open Problem5 Problem5.Omega ConversionCore ConversionNormal FiniteClients
open OpenObservations BinderMaps CriticalDemands

/-- Both operands may have arbitrary types, in the same ambient contexts. -/
def Calls (p : Ty) : Prop :=
  ∀ {d g f v w t s}, F1.HasType d g f p → F1.HasType d g v t → F1.HasType d g w s →
    F1.HasType d g (.app (.app f v) w) t

/-- Recover an exact typing of a full K call even when its last rule
generalizes, instantiates or converts the result. -/
theorem Calls.restore (calls : Calls p) (wf : SubjectPreservation.WellFormed d g)
    (head : F1.HasType d g f p) (old : F1.HasType d g (.app (.app Term.kestrel v) w) t) :
    F1.HasType d g (.app (.app f v) w) t := by
  obtain ⟨_, _, _, ignored⟩ := SpliceFirst.app_parts old rfl
  exact calls head (SubjectPreservation.typing_steps old wf (SpliceOmega.selected_reduces_head v w)) ignored

private def generic (as ms rs : List Kind) (t s : Ty) : Ty :=
  .arr (VacuousPrefix.wrap as t) (VacuousPrefix.wrap ms (.arr s (VacuousPrefix.wrap rs t)))

private theorem generic_kind (as ms rs : List Kind) (fa : F1.FirstContext as)
    (fm : F1.FirstContext ms) (fr : F1.FirstContext rs)
    (kt : F1.HasKind d t .star) (ks : F1.HasKind d s .star) :
    F1.HasKind d (generic as ms rs t s) .star :=
  .arr (VacuousPrefix.kind as fa kt) (VacuousPrefix.kind ms fm (.arr ks (VacuousPrefix.kind rs fr kt)))

private theorem wrap_atom (qs : List Kind) (j : Nat) :
    VacuousPrefix.wrap qs (.var j) = quantify qs (.var (qs.length + j)) := by
  simp [VacuousPrefix.wrap, shift_eq, Ty.rename]

private theorem wrap_rename (qs : List Kind) (t : Ty) (r : Nat → Nat) :
    (VacuousPrefix.wrap qs t).rename r = VacuousPrefix.wrap qs (t.rename r) := by
  simpa only [substVarRename] using VacuousPrefix.subst qs t (fun j => .var (r j))

private def request (as ms rs : List Kind) : Ty :=
  quantify [.star,.star] (generic as ms rs (.var 0) (.var 1))

private theorem call_row (as ms rs : List Kind) (fa : F1.FirstContext as) :
    Nonempty (ProjectionRows.Row as ms rs (request as ms rs)) := by
  let xs := as.map (fun k => LookupHeads.firstConstant k Rigid.unitTy)
  have same : ProjectionForm.body as ms rs (.var as.length) (.var (ms.length + 1)) xs =
      generic as ms rs (.var 0) (.var 1) := by
    have middle (t : Ty) : VacuousPrefix.wrap ms t = quantify ms (renameDepth ms.length t) := rfl
    unfold ProjectionForm.body generic
    rw [VacuousPrefix.atom_result as (rs ++ ms) xs (by simp [xs]), wrap_atom as,
      middle, shift_eq, Ty.rename, wrap_rename, Ty.rename, Ty.rename, wrap_atom rs]
    simp [List.length_append]
  refine ⟨⟨[.star,.star], .var as.length, .var (ms.length+1), xs,
    ⟨inferInstance, inferInstance, trivial⟩, .var (by simp),
    .var (by simp),
    VacuousPrefix.fillers as fa, ?_⟩⟩
  rw [same]
  exact .refl

private theorem actual (as ms rs : List Kind) (fa : F1.FirstContext as)
    (fm : F1.FirstContext ms) (fr : F1.FirstContext rs) (read : Serves p (request as ms rs)) :
    Calls p := by
  intro d g f v w t s head arg ignored
  have kt := F1.Boundary.typing_is_proper arg
  have ks := F1.Boundary.typing_is_proper ignored
  let sub (i : Nat) := if i = 0 then t else s
  have valid (j k) (atK : [Kind.star, Kind.star][j]? = some k) (_ : F1.FirstKind k) :
      F1.HasKind d (sub j) k := by
    cases j with
    | zero => cases atK; exact kt
    | succ j => cases j with
      | zero => cases atK; exact ks
      | succ j => simp at atK
  have openKind := generic_kind as ms rs fa fm fr
    (F1.HasKind.var (d := [.star,.star]) (i := 0) rfl) (F1.HasKind.var (i := 1) rfl)
  have fromHead := QuantifiedClients.specialize_prefix
    (ks := [.star,.star]) ⟨inferInstance, inferInstance, trivial⟩ openKind sub valid
    (CallCompatibleIdentity.use_at read head)
  have spec : F1.HasType d g f (generic as ms rs t s) := by
    simpa [generic, Ty.subst, VacuousPrefix.subst, sub] using fromHead
  have first := F1.HasType.app spec (VacuousPrefix.add as fa arg)
  have arrow := VacuousPrefix.remove ms fm (.arr ks (VacuousPrefix.kind rs fr kt)) first
  exact VacuousPrefix.remove rs fr kt (.app arrow ignored)

/-- A declaration chosen from any one closed bare type of K also serves
every fully applied call at the exact type of the first operand. -/
theorem one_bare (src : F1.HasType [] [] Term.kestrel b) :
    ∃ p, F1.HasType [] [] Term.kestrel p ∧ Serves p b ∧ Calls p := by
  let kb := F1.Boundary.typing_is_proper src
  obtain ⟨outer, as, ms, rs, body, discarded, vs, _, _, values, shape⟩ :=
    ProjectionSource.from_kestrel (F1.Embedding.hasType_embed src)
  have k := F1.Embedding.hasKind_embed kb
  obtain ⟨fa, fm, fr, original⟩ :=
    ProjectionRows.from_lookup k shape values (HasType.var (i := 0) rfl k) kb
  let target (i : Fin 2) := if i = 0 then b else request as ms rs
  have rows (i : Fin 2) : Nonempty (ProjectionRows.Row as ms rs (target i)) := by
    by_cases h : i = 0
    · simpa [target,h] using original
    · simpa [target,h] using call_row as ms rs fa
  let row i := Classical.choice (rows i)
  obtain ⟨p, prod, uses⟩ := ProjectionFamilies.join_rows as ms rs fa fm fr
    (fun i => (row i).context) (fun i => (row i).retained) (fun i => (row i).discarded)
    (fun i => (row i).inputs) (fun i => (row i).first) (fun i => (row i).retainedKind)
    (fun i => (row i).discardedKind) (fun i => (row i).inputKinds)
  have kind (i : Fin 2) : F1.HasKind [] (target i) .star := by
    by_cases h : i = 0
    · simpa [target,h] using kb
    · simp only [target, if_neg h, request]
      exact .all (.all (generic_kind as ms rs fa fm fr (.var rfl) (.var rfl)))
  have read (i : Fin 2) : Serves p (target i) :=
    .conv (uses i) (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper (uses i))
      (kind i) (row i).endpoint) (kind i)
  exact ⟨p, prod, by simpa [target] using read 0,
    actual as ms rs fa fm fr (by simpa [target] using read 1)⟩

/-- Bare requests from a common Fω source and an unrestricted family of
fully applied calls can all use one closed first-order declaration of K. -/
theorem finite_bare (src : HasType [] [] Term.kestrel a) (b : Fin n → Ty)
    (kb : ∀ i, F1.HasKind [] (b i) .star) (uses : ∀ i, HasType [] [a] (.var 0) (b i)) :
    ∃ p, F1.HasType [] [] Term.kestrel p ∧ (∀ i, Serves p (b i)) ∧ Calls p := by
  obtain ⟨q, old, reads⟩ := FiniteProjection.all_finite src b kb uses
  obtain ⟨p, prod, read, calls⟩ := one_bare old
  exact ⟨p, prod, fun i => CallCompatibleIdentity.use_at (reads i) read, calls⟩

end FrontierResearch.Lowering.FullProjectionCalls
