import FrontierResearch.Lowering.VectorFamilies
import FrontierResearch.Lowering.TransportBoundaryMap

/-! Adding, specializing and removing unused first-order universal binders
without changing any free type variables or the raw term. -/
namespace FrontierResearch.Lowering.VacuousPrefix

open Problem5 Problem5.Omega ConversionCore FiniteClients OpenObservations BinderMaps SimultaneousInputs

/-- Weaken all free variables of t before adding the unused binders. -/
def wrap (qs : List Kind) (t : Ty) : Ty := quantify qs (renameDepth qs.length t)

/-- Closed first-order values for an unused list of constructor inputs. -/
theorem fillers (ks : List Kind) (first : F1.FirstContext ks) :
    FirstArguments d ks (ks.map (fun k => LookupHeads.firstConstant k Rigid.unitTy)) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    exact .cons (LookupHeads.firstConstant_kind (.all (.arr (.var rfl) (.var rfl))) first.1)
      (ih first.2)

private theorem prefix_tail (xs : List Ty) (j : Nat) : prefixSub xs (xs.length + j) = .var j := by
  induction xs with
  | nil => simp [prefixSub]
  | cons _ xs ih => simpa [prefixSub, Nat.succ_add] using ih

private theorem outer_index (n : Nat) (r : Nat → Nat) : liftRenN n r n = n + r 0 := by
  induction n with
  | zero => simp [liftRenN]
  | succ n ih => simp [liftRenN, upRen, ih, Nat.succ_add]

/-- The retained type variable lies just beyond all argument binders. -/
theorem atom_result (as rs : List Kind) (xs : List Ty) (len : xs.length = as.length) :
    (shiftPast as rs (.var as.length)).subst (prefixSub xs) = .var rs.length := by
  change prefixSub xs (liftRenN as.length (fun j => rs.length + j) as.length) = _
  rw [outer_index, Nat.add_zero, ← len]
  exact prefix_tail xs rs.length

private theorem close_prefix (qs : List Kind) (first : F1.FirstContext qs)
    (h : F1.HasType (qs ++ d) (g.map (renameDepth qs.length)) m b) :
    F1.HasType d g m (quantify qs b) := by
  induction qs generalizing b with
  | nil => simpa [quantify, renameDepth] using h
  | cons q qs ih =>
    letI : F1.FirstKind q := first.1
    apply ih first.2 (b := .all q b)
    apply F1.HasType.gen
    simpa [List.map_map, Function.comp_def, renameDepth] using h

private theorem raise_typing (qs : List Kind) (h : F1.HasType d g v t) :
    F1.HasType (qs ++ d) (g.map (renameDepth qs.length)) v (renameDepth qs.length t) := by
  have raised := TransportBoundaryMap.rename_typing h (e := qs ++ d)
    (r := fun j => qs.length + j) (by intro i k hi; simpa [List.getElem?_append, Nat.not_lt.mpr (Nat.le_add_right ..)] using hi)
  have eq : renameDepth qs.length = fun t => t.rename (fun j => qs.length + j) :=
    funext (shift_eq _)
  simpa only [eq] using raised

/-- Remove an unused prefix by instantiating at closed values of its kinds. -/
theorem remove (qs : List Kind) (first : F1.FirstContext qs) (kt : F1.HasKind d t .star)
    (h : F1.HasType d g m (wrap qs t)) : F1.HasType d g m t := by
  let xs := qs.map (fun k => LookupHeads.firstConstant k Rigid.unitTy)
  have kind : F1.HasKind (qs ++ d) (renameDepth qs.length t) .star := by
    rw [shift_eq]
    exact F1.Boundary.kind_rename kt (by intro i k hi; simpa [List.getElem?_append, Nat.not_lt.mpr (Nat.le_add_right ..)] using hi)
  have raw := VectorFamilies.specialize_prefix_dep (xs := xs) first (fillers _ first) kind h
  rw [shift_eq, tySR] at raw
  have tail : (fun j => prefixSub xs (qs.length + j)) = Ty.var := by
    funext j
    simpa [xs] using prefix_tail xs j
  rwa [tail, tyIdentity] at raw

/-- Generalize a typed term at each unused binder. -/
theorem add (qs : List Kind) (first : F1.FirstContext qs) (h : F1.HasType d g m t) :
    F1.HasType d g m (wrap qs t) := close_prefix qs first (raise_typing qs h)

/-- Kinding of a vacuously quantified proper type. -/
theorem kind (qs : List Kind) (first : F1.FirstContext qs) (kt : F1.HasKind d t .star) :
    F1.HasKind d (wrap qs t) .star :=
  F1.Boundary.typing_is_proper (add qs first (F1.HasType.var (i := 0) (g := [t]) rfl kt))

/-- Substituting for ambient variables commutes with the unused prefix. -/
theorem subst (qs : List Kind) (t : Ty) (s : Nat → Ty) :
    (wrap qs t).subst s = wrap qs (t.subst s) := by
  unfold wrap
  rw [IdentityDomain.quantify_subst, shift_eq, shift_eq, tySR, tyRS]
  congr 1
  apply congrArg (fun σ => t.subst σ)
  funext i
  rw [liftSubN_at, shift_eq]

end FrontierResearch.Lowering.VacuousPrefix
