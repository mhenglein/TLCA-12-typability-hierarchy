import FrontierResearch.Lowering.TransportBoundaryMap
import FrontierResearch.Lowering.TransportColumns

/-! A high constructor can be observed at open unary inputs that depend on
outer parameters. Reserve one column per input before the parameter is
known. After substitution, equal normal forms can share a column. -/
namespace FrontierResearch.Lowering.TransportFamily

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open Finite (SlotExpr)
open FiniteClients LocalKinding TransportShape LocalColumns
open TransportBoundaryMap (relabel)
open ProducersSyntax (omega_rename)

variable {xs : List Ty} {v : Fin xs.length → Ty}

/-- Gᵢ is external to H. Moving it below H and the inner proper binders
keeps all its free variables attached to the original context. -/
def body (v : Fin xs.length → Ty) (n : Nat) : SlotExpr xs → Ty
  | .slot i => .app (.var n) (renameDepth n ((v i).rename Nat.succ))
  | .arr x y => .arr (body v n x) (body v n y)
  | .all b => .all .star (body v (n+1) b)

def scheme (v : Fin xs.length → Ty) (e : SlotExpr xs) := Ty.all Finite.highKind (body v 0 e)

private theorem shift_var (n i : Nat) : renameDepth n (.var i) = .var (n + i) := by
  induction n with
  | zero => simp [renameDepth]
  | succ n ih => simp [renameDepth, ih, Ty.rename, Nat.succ_add]

private theorem body_kind (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs) (n : Nat) :
    HasKind (under (Finite.highKind :: d) n) (body v n e) .star := by
  induction e generalizing n with
  | slot i =>
    have head := lift_kind (HasKind.var (show (Finite.highKind :: d)[0]? = some Finite.highKind from rfl)) n
    rw [shift_var, Nat.add_zero] at head
    exact .app head (lift_kind (omega_rename (hv i) (r := Nat.succ) (fun {_ _} h => h)) n)
  | arr _ _ ia ib => exact .arr (ia n) (ib n)
  | all _ ih => exact .all (ih (n+1))

theorem scheme_kind (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs) :
    HasKind d (scheme v e) .star := .all (body_kind hv e 0)

private theorem under_sub (s : Nat → Ty) (t : Ty) (n : Nat) :
    (renameDepth n t).subst (liftSubN n s) = renameDepth n (t.subst s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [renameDepth, liftSubN, tySR, ← ih, tyRS]; rfl

private theorem lifted_input (s : Nat → Ty) (t : Ty) :
    (t.rename Nat.succ).subst (liftSub s) = (t.subst s).rename Nat.succ := by
  rw [tySR, tyRS]
  rfl

private theorem body_sub (s : Nat → Ty) (v : Fin xs.length → Ty) (n : Nat) (e : SlotExpr xs) :
    (body v n e).subst (liftSubN n (liftSub s)) = body (fun i => (v i).subst s) n e := by
  induction e generalizing n with
  | slot i =>
    have head := liftSubN_at n (liftSub s) 0
    simp only [Nat.add_zero, liftSub, shift_var] at head
    simp only [body, Ty.subst, head, under_sub, lifted_input]
  | arr _ _ ia ib => simp only [body, Ty.subst, ia, ib]
  | all _ ih => exact congrArg (Ty.all .star) (ih (n+1))

theorem scheme_sub (s : Nat → Ty) (v : Fin xs.length → Ty) (e : SlotExpr xs) :
    (scheme v e).subst s = scheme (fun i => (v i).subst s) e := by
  exact congrArg (Ty.all Finite.highKind) (body_sub s v 0 e)

private theorem shape_instance (f : Ty) (v : Fin xs.length → Ty) (e : SlotExpr xs) (n : Nat) :
    (body v n e).subst (liftSubN n (oneSub f)) =
      fill (atIndex (fun i => Ty.app f (v i))) n e := by
  induction e generalizing n with
  | slot i =>
    have head := liftSubN_at n (oneSub f) 0
    simp only [Nat.add_zero, oneSub] at head
    simp only [body, Ty.subst, head, under_sub, tySR, oneSub, tyIdentity,
      fill, atIndex_eq, renameDepth_app]
  | arr _ _ ia ib => simp only [body, Ty.subst, fill, ia, ib]
  | all _ ih => exact congrArg (Ty.all .star) (ih (n+1))

theorem target_kind (e : SlotExpr xs) : F1.HasKind d (lowScheme xs e) .star := by
  apply Shared.closed_kind
  apply closeSlots_kind
  simpa using Finite.first_kind_of_shape xs 0 e

/-- F Gᵢ can be open and can have higher-order quantifiers. No input or
output has to be representable by a convertible F₁ type. -/
theorem eliminate (R : Reader) (e : SlotExpr xs) (hv : ∀ i, HasKind d (v i) Finite.unaryKind)
    (hf : HasKind d f Finite.highKind) (t : F1.HasType (d.map LocalProjection.cut) g m (lowScheme xs e)) :
    F1.HasType (d.map LocalProjection.cut) g m
      (translate R (kind_inst (body_kind hv e 0) hf)) := by
  let rows (i : Fin xs.length) := Ty.app f (v i)
  let hr (i : Fin xs.length) : HasKind d (rows i) .star := .app hf (hv i)
  let vals := List.ofFn (fun i => translate R (hr i))
  have kinds : ∀ t ∈ vals, F1.HasKind (d.map LocalProjection.cut) t .star := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact translate_kind R (hr i)
  have filled := closeSlots_inst t vals (by simp [vals]) kinds
  have source : instantiate (body v 0 e) f = fill (atIndex rows) 0 e := shape_instance f v e 0
  have conv := translate_conv R (kind_inst (body_kind hv e 0) hf) (filled_kind rows hr 0 e)
    (show Conv (instantiate (body v 0 e) f) (fill (atIndex rows) 0 e) from source ▸ .refl)
  have eq := conv.trans (TransportColumns.translate_fill R rows hr 0 e)
  exact eq.symm ▸ (first_subst_fill_at e (prefixSub vals) 0) ▸ filled

def keys {v : Fin n → Ty} (hv : ∀ i : Fin n, HasKind d (v i) Finite.unaryKind) : List Ty :=
  (List.ofFn (fun i => (key (hv i)).val)).eraseDups

def column {v : Fin n → Ty} (hv : ∀ i : Fin n, HasKind d (v i) Finite.unaryKind) (i : Fin n) : Fin (keys hv).length :=
  ⟨(keys hv).idxOf (key (hv i)).val, List.idxOf_lt_length_of_mem
    (List.mem_eraseDups.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩

theorem column_value {v : Fin n → Ty} (hv : ∀ i : Fin n, HasKind d (v i) Finite.unaryKind) (i : Fin n) :
    (keys hv).get (column hv i) = (key (hv i)).val := List.getElem_idxOf (column hv i).isLt

theorem same_column_iff {v : Fin n → Ty} (hv : ∀ i : Fin n, HasKind d (v i) Finite.unaryKind) (i j : Fin n) :
    column hv i = column hv j ↔ Conv (v i) (v j) := by
  rw [← key_eq_iff (hv i) (hv j)]
  refine ⟨fun eq => (column_value hv i).symm.trans ((congrArg (keys hv).get eq).trans (column_value hv j)), ?_⟩
  intro eq
  apply Fin.ext
  exact congrArg (keys hv).idxOf eq

private theorem lift_conv (c : Conv a b) (n : Nat) : Conv (renameDepth n a) (renameDepth n b) := by
  induction n with
  | zero => exact c
  | succ n ih => exact convRename ih Nat.succ

private theorem body_congr {ys : List Ty} {w : Fin ys.length → Ty} (r : Fin xs.length → Fin ys.length) (e : SlotExpr xs)
    (c : ∀ i, Conv (v i) (w (r i))) (n : Nat) : Conv (body v n e) (body w n (relabel r e)) := by
  induction e generalizing n with
  | slot i => exact .app .refl (lift_conv (convRename (c i) Nat.succ) n)
  | arr _ _ ia ib => exact .arr (ia n) (ib n)
  | all _ ih => exact .all (ih (n+1))

theorem key_kind_at {v : Fin n → Ty} (hv : ∀ i, HasKind d (v i) Finite.unaryKind)
    (j : Fin (keys hv).length) : HasKind d ((keys hv).get j) Finite.unaryKind := by
  have mem := List.mem_eraseDups.mp (show (keys hv).get j ∈ keys hv from List.get_mem _ _)
  obtain ⟨i, eq⟩ := List.mem_ofFn.mp mem
  exact eq ▸ key_kind (hv i)

theorem grouped_body (e : SlotExpr xs) (hv : ∀ i, HasKind d (v i) Finite.unaryKind) :
    Conv (body v 0 e) (body (keys hv).get 0 (relabel (column hv) e)) := by
  apply body_congr
  intro i
  rw [column_value]
  exact (key (hv i)).property.2

/-- An ordinary instance determines its own quotient of the reserved slots.
Both the ordinary substitution and the change in width keep the raw value. -/
theorem regroup (e : SlotExpr xs) (hv : ∀ i, HasKind (q :: d) (v i) Finite.unaryKind)
    (ht : HasKind d t q) (src : HasType d g m (.all q (scheme v e)))
    (dst : F1.HasType kctx target m (lowScheme xs e)) :
    let actual := fun i => kind_inst (hv i) ht
    let grouped := relabel (column actual) e
    HasType d g m (scheme (keys actual).get grouped) ∧
      F1.HasType kctx target m (lowScheme (keys actual) grouped) := by
  dsimp only
  let actual := fun i => kind_inst (hv i) ht
  have atParam := HasType.inst src ht
  change HasType _ _ _ ((scheme v e).subst (oneSub t)) at atParam
  rw [scheme_sub] at atParam
  exact ⟨.conv atParam (.all (grouped_body e actual)) (scheme_kind (key_kind_at actual) _),
    TransportBoundaryMap.reindex e (column actual) dst⟩

end FrontierResearch.Lowering.TransportFamily
