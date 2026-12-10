import FrontierResearch.Lowering.DependentExtraction

/-! A client's context is recovered by substituting for the shared prefix.
This recovery commutes with moving the domain variable past the fresh
result variable. -/
namespace FrontierResearch.Lowering.DependentFamilies

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients GenericInterfaceSelectors OpenObservations QuantifiedClients DependentExtraction

private def place (block : ContextBlock d big) (t : Ty) : Ty :=
  t.rename (upRen (fun j => block.index j + 1))

private def selectEnv (block : ContextBlock d big) (i : Fin n) : Nat → Ty
  | 0 => projection i
  | j+1 => block.value j

private theorem place_kind (block : ContextBlock d big) (h : F1.HasKind (q :: d) t k) :
    F1.HasKind (q :: s :: big) (place block t) k := by
  apply F1.Boundary.kind_rename h
  intro j r hj
  cases j with
  | zero => exact hj
  | succ j => exact block.index_kind j r hj

private theorem select_valid (block : ContextBlock d big) (i : Fin n)
    (lookup : (arrows n .star :: big)[j]? = some k) (hk : F1.FirstKind k) :
    F1.HasKind d (selectEnv block i j) k := by
  cases j with
  | zero => obtain rfl := Option.some.inj lookup; exact projection_kind i
  | succ j => exact block.value_kind j k lookup hk

private theorem lifted_valid (block : ContextBlock d big) (i : Fin n)
    (lookup : (q :: arrows n .star :: big)[j]? = some k) (hk : F1.FirstKind k) :
    F1.HasKind (q :: d) (liftSub (selectEnv block i) j) k := by
  cases j with
  | zero => exact F1.HasKind.var (i := 0) lookup
  | succ j => exact F1.Boundary.kind_rename (select_valid block i lookup hk) (fun h => h)

private theorem restore_place (block : ContextBlock d big) (i : Fin n)
    (h : F1.HasKind (q :: d) t k) :
    (place block t).subst (liftSub (selectEnv block i)) = t := by
  unfold place
  rw [tySR]
  refine Eq.trans ?_ (tyIdentity t)
  apply Shared.scoped_sub (F1.Embedding.hasKind_embed h)
  intro j r hj
  cases j with
  | zero => rfl
  | succ j =>
    change (block.value (block.index j)).rename Nat.succ = .var (j+1)
    rw [block.restore j r hj]
    rfl

/-- Move the result binder into a template whose head variable is G. The
same client substitution acts on the other free variables on either side. -/
private theorem weakening_subst (b : Ty) (s : Nat → Ty) :
    (b.rename (upRen Nat.succ)).subst (liftSub (liftSub s)) =
    (b.subst (liftSub s)).rename (upRen Nat.succ) := by
  rw [tySR, tyRS]
  apply congrArg (fun f => b.subst f)
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((s i).rename Nat.succ).rename Nat.succ = ((s i).rename Nat.succ).rename (upRen Nat.succ)
    rw [tyRR, tyRR]
    rfl

private theorem weaken_row (b : F1.HasKind (k :: d) t j) :
    F1.HasKind (k :: q :: d) (t.rename (upRen Nat.succ)) j := by
  apply F1.Boundary.kind_rename b
  intro i _ h
  cases i <;> exact h

private theorem projection_shift (i : Fin n) : (projection i).rename Nat.succ = projection i := by
  rw [← substVarRename, Shared.closed_omega_sub (F1.Embedding.hasKind_embed (projection_kind (d := []) i))]

private theorem vector_kind (hsel : F1.HasKind d s (arrows n .star))
    (h : ∀ i : Fin n, F1.HasKind d (rows i) .star) :
    F1.HasKind d (applyVector s rows) .star := by
  apply apply_kind (args := List.ofFn rows) (by simpa using hsel)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact h i

private theorem request_subst (δ κ : Kind) (b v : Ty) (s : Nat → Ty) :
    (request δ κ b v).subst s = request δ κ (b.subst (liftSub s)) (v.subst (liftSub s)) := by
  unfold request
  simp only [Ty.subst, instSub, weakening_subst]

private theorem identity_at [F1.FirstKind δ] [F1.FirstKind κ]
    (b : F1.HasKind (κ :: d) row .star) (v : F1.HasKind (δ :: d) arg κ) :
    F1.HasType d [] Term.identity (request δ κ row arg) := by
  apply F1.HasType.lam (.all b)
  apply F1.HasType.gen
  exact .inst (.var rfl (.all (weaken_row b))) v

/-- Each row supplies a body in G and an input under Y. One choice is made
in both places. Each client then restores its own outer binders. -/
private theorem join_with [F1.FirstKind δ] [F1.FirstKind κ]
    (choose : Ty → (Fin n → Ty) → Ty)
    (choose_kind : ∀ {e s v}, F1.HasKind e s (arrows n .star) → (∀ i, F1.HasKind e (v i) κ) →
      F1.HasKind e (choose s v) κ)
    (choose_sub : ∀ s v (σ : Nat → Ty),
      (choose s v).subst σ = choose (s.subst σ) (fun j => (v j).subst σ))
    (observes : ∀ {e t} (i : Fin n) (v : Fin n → Ty), F1.FirstContext e →
      F1.HasKind (κ :: e) t .star → (∀ j, F1.HasKind e (v j) κ) →
      Conv (instantiate t (choose (projection i) v)) (instantiate t (v i)))
    (ds : Fin n → List Kind) (b v : Fin n → Ty)
    (ctx : ∀ i, F1.FirstContext (ds i)) (kb : ∀ i, F1.HasKind (κ :: ds i) (b i) .star)
    (kv : ∀ i, F1.HasKind (δ :: ds i) (v i) κ) :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      ∀ i, F1.HasType [] [p] (.var 0) (quantify (ds i) (request δ κ (b i) (v i))) := by
  obtain ⟨big, first, blocks⟩ := common_blocks ds ctx
  let block i := Classical.choice (blocks i)
  let allKs := arrows n .star :: big
  let rows i := place (block i) (b i)
  let inputs i := place (block i) (v i)
  let joined := applyVector (.var 1) rows
  let arg := choose (.var 1) inputs
  have full : F1.HasKind (κ :: allKs) joined .star :=
    vector_kind (.var rfl) (fun i => place_kind (block i) (kb i))
  have inputKind j : F1.HasKind (δ :: allKs) (inputs j) κ := place_kind (block j) (kv j)
  have ki : F1.HasKind (δ :: allKs) arg κ := choose_kind (.var rfl) inputKind
  have allFirst : F1.FirstContext allKs := ⟨inferInstance, first⟩
  have ident := identity_at full ki
  let p := quantify allKs (request δ κ joined arg)
  have prod : F1.HasType [] [] Term.identity p := close_supplier allFirst ident
  have kp := F1.Boundary.typing_is_proper prod
  refine ⟨p, prod, ?_⟩
  intro i
  let s := selectEnv (block i) i
  let vs j := (inputs j).subst (liftSub s)
  have ks (j) : F1.HasKind (δ :: ds i) (vs j) κ :=
    F1.Boundary.kind_subst (inputKind j) (fun h hk => lifted_valid (block i) i h hk)
  have useP := F1.HasType.var (i := 0) (g := [p]) (d := ds i) rfl (Shared.closed_kind kp)
  have applied := specialize_prefix allFirst (F1.Boundary.typing_is_proper ident) s
    (fun _ _ h hk => select_valid (block i) i h hk) useP
  have row : Conv (joined.subst (liftSub s)) (b i) := by
    dsimp only [joined]
    rw [StateTransition.vector_sub]
    change Conv (applyVector ((projection i).rename Nat.succ) _) _
    rw [projection_shift]
    apply (selects_raw i _).trans
    rw [show (rows i).subst (liftSub s) = b i from restore_place (block i) i (kb i)]
    exact .refl
  have arg_eq : arg.subst (liftSub s) = choose (projection i) vs := by
    dsimp only [arg]
    rw [choose_sub]
    change choose ((projection i).rename Nat.succ) vs = _
    rw [projection_shift]
  have selected := observes (e := δ :: ds i) i vs ⟨inferInstance, ctx i⟩ (weaken_row (q := δ) (kb i)) ks
  have vi : vs i = v i := restore_place (block i) i (kv i)
  rw [vi] at selected
  have cv : Conv ((request δ κ joined arg).subst s) (request δ κ (b i) (v i)) := by
    rw [request_subst, arg_eq]
    exact .arr (.all row) (.all ((LocalKinding.inst_congr (convRename row _) .refl).trans selected))
  have wanted := F1.Boundary.typing_is_proper (identity_at (kb i) (kv i))
  exact close_lookup (ctx i) kp (.conv applied
    (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper applied) wanted cv) wanted)

/-- For a proper input kind, an ordinary type projection chooses the input. -/
theorem join_proper_rows [F1.FirstKind δ]
    (ds : Fin n → List Kind) (b v : Fin n → Ty)
    (ctx : ∀ i, F1.FirstContext (ds i)) (kb : ∀ i, F1.HasKind (.star :: ds i) (b i) .star)
    (kv : ∀ i, F1.HasKind (δ :: ds i) (v i) .star) :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      ∀ i, F1.HasType [] [p] (.var 0) (quantify (ds i) (request δ .star (b i) (v i))) :=
  join_with applyVector vector_kind StateTransition.vector_sub
    (fun i v _ _ _ => LocalKinding.inst_congr .refl (selects_raw i v)) ds b v ctx kb kv

private structure Client (δ κ : Kind) (t : Ty) where
  context : List Kind
  row : Ty
  input : Ty
  first : F1.FirstContext context
  rowKind : F1.HasKind (κ :: context) row .star
  inputKind : F1.HasKind (δ :: context) input κ
  endpoint : Conv (quantify context (request δ κ row input)) t

/-- Each demand is an actual unrestricted lookup. Its outer prefix, body
and input may differ from those of every other demand in the family. -/
theorem all_finite_proper [F1.FirstKind δ] (t : Fin n → Ty)
    (kt : ∀ i, F1.HasKind [] (t i) .star)
    (use : ∀ i, HasType [] [source δ .star] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  have hasRow (i : Fin n) : Nonempty (Client δ .star (t i)) := by
    obtain ⟨ds, b, v, first, kb, kv, back⟩ := DependentExtraction.extract (t i) (kt i) (use i)
    exact ⟨⟨ds, b, v, first, kb, kv, back⟩⟩
  let c i := Classical.choice (hasRow i)
  obtain ⟨p, prod, look⟩ := join_proper_rows (fun i => (c i).context)
    (fun i => (c i).row) (fun i => (c i).input) (fun i => (c i).first)
    (fun i => (c i).rowKind) (fun i => (c i).inputKind)
  refine ⟨p, prod, ?_⟩
  intro i
  exact .conv (look i) (ConversionReflection.reflect_conv
    (F1.Boundary.typing_is_proper (look i)) (kt i) (c i).endpoint) (kt i)

end FrontierResearch.Lowering.DependentFamilies
