import TLCA12.AdapterTerm
import TLCA12.FoldLayout

/-! Include one spare entry in each enumeration for a value that
can be passed through unchanged. This handles external vertices.
The decoding uses just a right inverse, never distinct indices. -/
namespace TLCA12.Offset.Adapter
open FomegaCollapse Network Fold

structure Table (V : Type) where
  n : Nat
  item : Fin n → Option V
  index : Option V → Fin n
  read : ∀ v, item (index v) = v

variable {V E X : Type} {K : List Kind} {r : Nat}

theorem table (h : FiniteGraph V) : Nonempty (Table V) := by
  classical
  obtain ⟨xs,_,all⟩ := h
  let ys := none :: xs.map some
  have mem : ∀ a : Option V, a ∈ ys := by
    intro a
    cases a <;> simp [ys,all]
  let i (a : Option V) : Fin ys.length := ⟨ys.idxOf a,List.idxOf_lt_length_iff.mpr (mem a)⟩
  exact ⟨ys.length,ys.get,i,fun a => List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem a))⟩

variable (G : Diagram V E X) (vs : Table V) (es : Table E) (p : V → Option Tm)

/-- Each port, even if unmentioned, has a designated output position. -/
def supplier (i : Fin es.n) : Fin vs.n := vs.index ((es.item i).map G.src)

def slot (v : V) (i : Nat) : Nat :=
  match (G.slots v)[i]? with
  | some e => (es.index (some e)).val
  | none => es.n

def field (j : Fin vs.n) : Tm :=
  match vs.item j with
  | none => .var (es.index none).val
  | some v =>
    match p v with
    | none => .var (es.index none).val
    | some t => t.ren (slot G es v)

theorem lookup (U : Fin es.n → Con K .star) (v : V) (i : Nat) :
    (List.ofFn U)[slot G es v i]? =
      ((G.slots v).map (fun e => U (es.index (some e))))[i]? := by
  rw [List.getElem?_map]
  unfold slot
  cases h : (G.slots v)[i]? with
  | none => simp
  | some e => exact Fold.get _ _

theorem field_iff {U : Fin es.n → Con K .star} {A : Con K .star}
    {t : Tm} {v : V} (h : p v = some t) :
    Ranked r (List.ofFn U) (field G vs es p (vs.index (some v))) A ↔
      Ranked r ((G.slots v).map (fun e => U (es.index (some e)))) t A := by
  simp only [field,vs.read,h]
  exact ⟨fun g => Ranked.unrename _ g (fun i _ e => (lookup G es U v i).symm.trans e),
    fun g => g.rename _ (fun i _ e => (lookup G es U v i).trans e)⟩

end TLCA12.Offset.Adapter
