import FrontierResearch.Lowering.PointwiseSource

/-! Calling an inferred carrier at a source specialization. Pad the caller's
coordinates inside the call, then remove the padding from its result. -/
namespace FrontierResearch.Lowering.PointwiseCalls

open Problem5 Problem5.Omega ConversionCore FiniteClients TransportFamily
open Finite (SlotExpr)
open TransportBoundaryMap (relabel)
open GenericInterfaceSelectors GenericInterfaceSelectorsSource LocalKinding

private theorem relabel_twice {xs ys zs : List Ty}
    (r : Fin xs.length → Fin ys.length) (s : Fin ys.length → Fin zs.length) (e : SlotExpr xs) :
    relabel s (relabel r e) = relabel (fun i => s (r i)) e := by
  induction e with
  | slot => rfl
  | arr _ _ l u => simp only [relabel, l, u]
  | all _ ih => exact congrArg SlotExpr.all ih

private theorem distinct_keys (xs : List Ty) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact .nil
  | cons t ts =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], distinct_keys _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Removing the padding recovers each actual source conversion class. -/
theorem unpad {v : Fin n → Ty} (hv : ∀ i, HasKind d (v i) Finite.unaryKind)
    (j : Fin (keys hv).length) : column hv (firstOriginal hv j) = j := by
  apply Fin.ext
  change (keys hv).idxOf (ConversionKeys.key (hv (firstOriginal hv j))).val = j.val
  rw [original_value]
  exact List.Nodup.idxOf_getElem (distinct_keys _) j.val j.isLt

def grouped {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs) : Ty :=
  lowScheme (keys hv) (relabel (column hv) e)

/-- The function keeps its fixed declaration. Its application returns a
computed value with exactly the caller's grouping, ready for another call. -/
theorem apply_grouped {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (a b : SlotExpr xs)
    (hf : F1.HasType k g f (carrierScheme xs.length a b))
    (hp : F1.HasType k g p (grouped hv a)) :
    F1.HasType k g (.app f p) (grouped hv b) := by
  let pack := firstOriginal hv
  let part := column hv
  let padded := fun i => pack (part i)
  have arg := TransportBoundaryMap.reindex (relabel part a) pack hp
  rw [relabel_twice] at arg
  have result := apply_carrier a b padded hf arg
  have final := TransportBoundaryMap.reindex (relabel padded b) part result
  rw [relabel_twice] at final
  have eq : (fun i => part (padded i)) = part := funext (fun i => unpad hv (part i))
  rw [eq] at final
  exact final

private theorem append_source (h : HasType d g m a) (extra : List Ty) :
    HasType d (g ++ extra) m a := by
  induction h generalizing extra with
  | var look hk =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp look
    exact .var (by simpa [List.getElem?_append, lt] using look) hk
  | lam hk _ ih => exact .lam hk (ih extra)
  | app _ _ f u => exact .app (f extra) (u extra)
  | gen _ ih => apply HasType.gen; rw [List.map_append]; exact ih _
  | inst _ hk ih => exact .inst (ih extra) hk
  | conv _ c hk ih => exact .conv (ih extra) c hk

private theorem append_target (h : F1.HasType d g m a) (extra : List Ty) :
    F1.HasType d (g ++ extra) m a := by
  induction h generalizing extra with
  | var look hk =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp look
    exact .var (by simpa [List.getElem?_append, lt] using look) hk
  | lam hk _ ih => exact .lam hk (ih extra)
  | app _ _ f u => exact .app (f extra) (u extra)
  | gen _ ih => apply F1.HasType.gen; rw [List.map_append]; exact ih _
  | inst _ hk ih => exact .inst (ih extra) hk
  | conv _ c hk ih => exact .conv (ih extra) c hk

/-- Check a closed producer only after its source inputs have been grouped. -/
def checkProducer {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs) (p : Term) :=
  let ys := keys hv
  SchemeIntro.checkAt (List.replicate ys.length .star) [] p ((relabel (column hv) e).first ys 0)

theorem producer {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs)
    (ok : checkProducer hv e p = true) :
    HasType d g p (scheme v e) ∧ F1.HasType [] G p (grouped hv e) := by
  have hs := PointwiseSource.source_producer (g := g) (key_kind_at hv) (relabel (column hv) e) ok
  have ht : F1.HasType [] [] p (grouped hv e) :=
    Producers.generalize_many (keys hv).length (by simpa using SchemeIntro.checkAt_sound ok)
  exact ⟨.conv hs (Conv.all (grouped_body e hv)).sym (scheme_kind hv e), by simpa using append_target ht G⟩

/-- Apply a single source declaration at a caller's parameter. The exact
result is another high scheme on the source side and a grouped F₁ scheme on
the target side. The argument may itself be an application. -/
theorem call {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind (q :: d) (v i) Finite.unaryKind) (hx : HasKind d x q)
    (a b : SlotExpr xs)
    (fs : HasType d g f (.all q (.arr (scheme v a) (scheme v b))))
    (ft : F1.HasType k G f (carrierScheme xs.length a b))
    (ps : HasType d g p (scheme (fun i => instantiate (v i) x) a))
    (pt : F1.HasType k G p (grouped (fun i => kind_inst (hv i) hx) a)) :
    HasType d g (.app f p) (scheme (fun i => instantiate (v i) x) b) ∧
    F1.HasType k G (.app f p) (grouped (fun i => kind_inst (hv i) hx) b) := by
  have use := HasType.inst fs hx
  change HasType _ _ _ (.arr ((scheme v a).subst (oneSub x)) ((scheme v b).subst (oneSub x))) at use
  rw [scheme_sub, scheme_sub] at use
  exact ⟨.app use ps, apply_grouped _ a b ft pt⟩

end FrontierResearch.Lowering.PointwiseCalls
