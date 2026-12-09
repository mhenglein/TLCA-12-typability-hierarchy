import FrontierResearch.Lowering.TransportShape

/-! Identifying or permuting finitely many observed outputs is an admissible
same-term rule. In the reverse direction an identification can lose information. -/
namespace FrontierResearch.Lowering.TransportBoundaryMap

open Problem5 Problem5.Omega LocalShared Finite FiniteClients
open ConversionCore ConversionNormal

private theorem renaming_shift (g : List Ty) (r : Nat → Nat) :
    (g.map (Ty.rename Nat.succ)).map (Ty.rename (upRen r)) =
      (g.map (Ty.rename r)).map (Ty.rename Nat.succ) := by
  simp only [List.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply, tyRR]
  rfl

theorem rename_typing (h : F1.HasType d g m t) {r : Nat → Nat}
    (env : ∀ {i k}, d[i]? = some k → e[r i]? = some k) :
    F1.HasType e (g.map (Ty.rename r)) m (t.rename r) := by
  induction h generalizing e r with
  | var look hk => exact .var (Finite.map_getElem? _ look) (F1.Boundary.kind_rename hk env)
  | lam ha _ ih => exact .lam (F1.Boundary.kind_rename ha env) (ih env)
  | app _ _ ih ia => exact .app (ih env) (ia env)
  | @gen q d g m b _ h ih =>
    apply F1.HasType.gen
    rw [← renaming_shift]
    apply ih
    intro i k hi
    cases i with
    | zero => exact hi
    | succ i => exact env hi
  | inst _ ha ih =>
    rw [instRename]
    exact .inst (ih env) (F1.Boundary.kind_rename ha env)
  | conv h c hb ih =>
    have ka := F1.Boundary.kind_rename (F1.Boundary.typing_is_proper h) env
    have kb := F1.Boundary.kind_rename hb env
    exact .conv (ih env) (ConversionReflection.reflect_conv ka kb
      (convRename (F1.Embedding.conv_embed c) r)) kb

private theorem lift_typing (h : F1.HasType d g m t) (n : Nat) :
    F1.HasType (List.replicate n .star ++ d) (g.map (renameDepth n)) m (renameDepth n t) := by
  induction n with
  | zero => simpa [renameDepth] using h
  | succ n ih =>
    have shifted := rename_typing (r := Nat.succ) (e := Kind.star :: (List.replicate n Kind.star ++ d))
      ih (fun {_ _} hv => hv)
    simpa [List.replicate_succ, renameDepth, List.map_map, Function.comp_def] using shifted

def relabel {xs ys : List Ty} (f : Fin xs.length → Fin ys.length) : SlotExpr xs → SlotExpr ys
  | .slot i => .slot (f i)
  | .arr a b => .arr (relabel f a) (relabel f b)
  | .all b => .all (relabel f b)

private theorem rename_var (n i : Nat) : renameDepth n (.var i) = .var (n + i) := by
  induction n with
  | zero => simp [renameDepth]
  | succ n ih => simp [renameDepth, ih, Ty.rename, Nat.succ_add]

private theorem fill_vars {xs ys : List Ty} (f : Fin xs.length → Fin ys.length) (e : SlotExpr xs) (n : Nat) :
    fill (LocalColumns.atIndex (fun i => Ty.var (f i).val)) n e = (relabel f e).first ys n := by
  induction e generalizing n with
  | slot i => simp only [fill, LocalColumns.atIndex_eq, relabel, SlotExpr.first, rename_var]
  | arr a b ia ib => simp only [fill, relabel, SlotExpr.first, ia, ib]
  | all b ih => exact congrArg (Ty.all .star) (ih (n+1))

/-- Each old column may choose any new variable. Repetitions identify
columns, permutations change their order, and unused new variables are allowed. -/
theorem reindex {xs ys : List Ty} (body : SlotExpr xs) (f : Fin xs.length → Fin ys.length)
    (h : F1.HasType d g m (lowScheme xs body)) : F1.HasType d g m (lowScheme ys (relabel f body)) := by
  let n := ys.length
  let vals := List.ofFn (fun i => Ty.var (f i).val)
  have wk := lift_typing h n
  have closed : F1.HasKind [] (lowScheme xs body) .star := by
    apply closeSlots_kind
    simpa using first_kind_of_shape xs 0 body
  rw [closed_renameDepth (Shared.closed_sub closed)] at wk
  have hv : ∀ a ∈ vals, F1.HasKind (List.replicate n .star ++ d) a .star := by
    intro a mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    apply F1.HasKind.var
    have hi : (f i).val < n := (f i).isLt
    simp [List.getElem?_append, hi]
  have used := closeSlots_inst wk vals (by simp [vals]) hv
  apply Producers.generalize_many
  exact (fill_vars f body 0) ▸ (first_subst_fill_at body (prefixSub vals) 0) ▸ used

/-- The converse of column identification fails even for an inhabited
one-column type. Independent outputs would include a proof of False. -/
theorem merging_is_one_way :
    F1.HasType [] [] Term.identity Inhabitation.mergedType ∧
      (∀ m, ¬ F1.HasType [] [] m Inhabitation.independentType) :=
  ⟨Inhabitation.positive_identity, Inhabitation.no_closed_independent⟩

end FrontierResearch.Lowering.TransportBoundaryMap
