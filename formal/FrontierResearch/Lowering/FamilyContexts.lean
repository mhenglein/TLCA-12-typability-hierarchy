import FrontierResearch.Lowering.QuantifiedClients
import FrontierResearch.Lowering.PointwiseChoice

/-! Combine proper types from different caller contexts under a fixed list of
local kind binders. Each caller recovers its own context by substitution. -/
namespace FrontierResearch.Lowering.FamilyContexts

open Problem5 Problem5.Omega ConversionCore ConversionNormal FiniteClients
open QuantifiedClients GenericInterfaceSelectors OpenObservations

/-- The extra first-order variable chooses a caller. Its value in that
caller is the corresponding closed projection. -/
def chosen (block : ContextBlock d big) (i : Fin n) :
    ContextBlock d (arrows n .star :: big) where
  index j := block.index j + 1
  value
    | 0 => projection i
    | j+1 => block.value j
  index_kind _ _ h := block.index_kind _ _ h
  value_kind j k look hk := by
    cases j with
    | zero => obtain rfl := Option.some.inj look; exact projection_kind i
    | succ j => exact block.value_kind j k look hk
  restore j k hj := block.restore j k hj

private def underOne (q : Kind) (block : ContextBlock d e) :
    ContextBlock (q :: d) (q :: e) where
  index := upRen block.index
  value := liftSub block.value
  index_kind j k hj := by cases j with
    | zero => exact hj
    | succ j => exact block.index_kind j k hj
  value_kind j k hj hk := by
    cases j with
    | zero => exact @F1.HasKind.var _ 0 _ hj hk
    | succ j => exact F1.Boundary.kind_rename (block.value_kind j k hj hk) (fun h => h)
  restore j k hj := by
    cases j with
    | zero => rfl
    | succ j =>
      change (block.value (block.index j)).rename Nat.succ = .var (j+1)
      rw [block.restore j k hj]
      rfl

/-- The local binders stay in scope at both ends of the substitution. -/
def under : (ks : List Kind) → ContextBlock d e → ContextBlock (ks ++ d) (ks ++ e)
  | [], block => block
  | q :: ks, block => underOne q (under ks block)

theorem under_value (ks : List Kind) (block : ContextBlock d e) :
    (under ks block).value = liftSubN ks.length block.value := by
  induction ks with
  | nil => rfl
  | cons q ks ih =>
    change liftSub (under ks block).value = liftSub (liftSubN ks.length block.value)
    rw [ih]

theorem place_kind (block : ContextBlock d e) (kt : F1.HasKind d t k) :
    F1.HasKind e (t.rename block.index) k :=
  F1.Boundary.kind_rename kt (fun {i k} h => block.index_kind i k h)

theorem restore (block : ContextBlock d e) (kt : F1.HasKind d t k) :
    (t.rename block.index).subst block.value = t := by
  rw [tySR]
  exact (Shared.scoped_sub (F1.Embedding.hasKind_embed kt) block.restore).trans (tyIdentity t)

variable {n : Nat} {ds : Fin n → List Kind}

/-- Select a proper row in the context that contains all caller prefixes. -/
def combined (ks : List Kind) (blocks : ∀ i : Fin n, ContextBlock (ds i) big)
    (rows : Fin n → Ty) : Ty :=
  applyVector (.var ks.length) (fun i => (rows i).rename (under ks (chosen (blocks i) i)).index)

theorem combined_kind (ks : List Kind) (blocks : ∀ i : Fin n, ContextBlock (ds i) big)
    (rows : Fin n → Ty) (good : ∀ i, F1.HasKind (ks ++ ds i) (rows i) .star) :
    F1.HasKind (ks ++ arrows n .star :: big) (combined ks blocks rows) .star := by
  apply apply_kind (args := List.ofFn _) (k := .star)
  · simpa using (F1.HasKind.var (d := ks ++ arrows n .star :: big) (i := ks.length)
      (k := arrows n .star) (by simp))
  · intro t mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact place_kind _ (good i)

private theorem projection_closed (i : Fin n) (m : Nat) :
    renameDepth m (projection i) = projection i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (renameDepth m (projection i)).rename Nat.succ = projection i
    rw [ih, ← substVarRename, Shared.closed_omega_sub (F1.Embedding.hasKind_embed (projection_kind (d := []) i))]

theorem combined_select (ks : List Kind) (blocks : ∀ i : Fin n, ContextBlock (ds i) big)
    (rows : Fin n → Ty) (good : ∀ i, F1.HasKind (ks ++ ds i) (rows i) .star) (i : Fin n) :
    Conv ((combined ks blocks rows).subst (liftSubN ks.length (chosen (blocks i) i).value)) (rows i) := by
  unfold combined
  rw [StateTransition.vector_sub]
  have select : ((Ty.var ks.length).subst (liftSubN ks.length (chosen (blocks i) i).value)) = projection i := by
    change liftSubN ks.length (chosen (blocks i) i).value (ks.length + 0) = projection i
    rw [liftSubN_at]
    exact projection_closed i _
  rw [select]
  apply (selects_raw i _).trans
  rw [← under_value, restore _ (good i)]
  exact .refl

/-- Close the shared declaration once. A caller can then reinstate its own
prefix and use a type convertible to its selected row. -/
theorem close_family (ctx : ∀ i : Fin n, F1.FirstContext (ds i)) (first : F1.FirstContext big)
    (blocks : ∀ i : Fin n, ContextBlock (ds i) big)
    (prod : F1.HasType (arrows n .star :: big) [] m t)
    (rows : Fin n → Ty) (good : ∀ i, F1.HasKind (ds i) (rows i) .star)
    (select : ∀ i, Conv (t.subst (chosen (blocks i) i).value) (rows i)) :
    ∃ p, F1.HasType [] [] m p ∧ ∀ i, F1.HasType [] [p] (.var 0) (quantify (ds i) (rows i)) := by
  have low : F1.FirstContext (arrows n .star :: big) := ⟨inferInstance,first⟩
  have closed := close_supplier low prod
  have kp := F1.Boundary.typing_is_proper closed
  refine ⟨_, closed, ?_⟩
  intro i
  let block := chosen (blocks i) i
  have use := F1.HasType.var (i := 0) (g := [quantify (arrows n .star :: big) t])
    (d := ds i) rfl (Shared.closed_kind kp)
  have got := specialize_prefix low (F1.Boundary.typing_is_proper prod) block.value block.value_kind use
  exact close_lookup (ctx i) kp (.conv got
    (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper got) (good i) (select i)) (good i))

end FrontierResearch.Lowering.FamilyContexts
