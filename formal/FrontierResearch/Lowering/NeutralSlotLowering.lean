import FrontierResearch.Lowering.ObservationSlots
import FrontierResearch.Lowering.CanonicalSlotTable
import FrontierResearch.Lowering.SlotRecognition

/-! Lower a supplier with one neutral higher-order constructor H. The inputs to
H may be any given finite list of closed unary Fω constructors. Normalize and
merge that list, then use the executable test on the actual source trace. -/
namespace FrontierResearch.Lowering.NeutralSlotLowering
open Problem5 Problem5.Omega OmegaTrace SlotTrace

structure Table (n : Nat) where
  value : Fin n → Ty
  kind : ∀ i, HasKind [] (value i) Rigid.unary
  normal : ∀ i, ConversionNormal.BetaNormal (value i)
  distinct : ObservationSlots.PairwiseDistinct value

/-- Form a checked table even if input spellings repeat or contain redexes. -/
def prepare (xs : Fin n → Ty) (kind : ∀ i, HasKind [] (xs i) Rigid.unary) :
    Table (CanonicalSlotTable.rows xs kind).length where
  value := (CanonicalSlotTable.rows xs kind).get
  kind i := (CanonicalSlotTable.row_info xs kind (List.get_mem _ i)).1
  normal i := (CanonicalSlotTable.row_info xs kind (List.get_mem _ i)).2
  distinct := by
    intro i j ne eq
    exact ne ((CanonicalSlotTable.row_positions xs kind i j).mp (eq ▸ Conv.refl))

def basis (v : Table n) (tail : List Kind) : Basis where
  target := List.replicate n .star ++ tail
  sub := ObservationSlots.sub v.value
  under d := (ObservationSlots.lift_sub v.value d).symm
  reflect := by
    intro pre a b ha hb cv
    exact ObservationSlots.reflect_conv_omega (d := pre) (tail := tail) (k := .star) v.value v.kind
      (fun i => ObservationSlots.closed_rename (v.kind i)) v.normal v.distinct
      (by simpa only [List.append_assoc] using ha) (by simpa only [List.append_assoc] using hb) cv

def reader (v : Table n) (tail : List Kind) : SlotRecognition.Reader (basis v tail) where
  decode := ObservationSlots.decode v.value
  normal := by
    intro pre t k hk hn
    exact ObservationSlots.sub_normal (xs := v.value) (d := pre) (tail := tail) (k := k)
      (fun i => ObservationSlots.closed_rename (v.kind i)) v.normal
      (by simpa [basis,List.append_assoc] using F1.Embedding.hasKind_embed hk) hn
  recover := by
    intro pre t k _ _
    exact ObservationSlots.decode_sub v.value (fun i => ObservationSlots.closed_rename (v.kind i))
      v.distinct pre.length t

private theorem first_slots (n : Nat) (ctx : F1.FirstContext tail) :
    F1.FirstContext (List.replicate n .star ++ tail) := by
  induction n with
  | zero => exact ctx
  | succ n ih => simpa [List.replicate_succ] using
      (show F1.FirstContext (.star :: (List.replicate n .star ++ tail)) from ⟨inferInstance,ih⟩)

/-- The check reads only the given source trace and the closed observations.
Choose one F₁ type for its term before supplying any first-order client. -/
theorem uniform (v : Table n) (ctx : F1.FirstContext tail)
    (src : Trace (Rigid.high :: tail) [] m a)
    (ok : SlotRecognition.traceOK (reader v tail) [] src = true) :
    ∃ p, F1.HasType [] [] m p ∧
      HasType [] [p] (.var 0) (OpenObservations.quantify (Rigid.high :: tail) a) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [OpenObservations.quantify (Rigid.high :: tail) a] (.var 0) t →
          F1.HasType d [p] (.var 0) t := by
  apply SlotTrace.uniform src ((SlotRecognition.traceOK_iff ..).mp ok) (first_slots n ctx)
  exact ObservationSlots.valid v.value tail v.kind []

/-- Open term variables can receive new first-order declarations. A nonempty
prefix adds ordinary type binders inside the distinguished high binder. -/
theorem open_typable (v : Table n) (ctx : F1.FirstContext (pre ++ (basis v tail).target))
    (src : Trace (pre ++ (Rigid.high :: tail)) g m a)
    (ok : SlotRecognition.traceOK (reader v tail) pre src = true)
    (env : ∀ a ∈ g, Fits (basis v tail) pre a .star) : F1.Typable m :=
  SlotTrace.open_typable src ((SlotRecognition.traceOK_iff ..).mp ok) ctx env

/-- For an open term, check each original free declaration with the same
source reader. Its first-order replacement is then shared by all its uses. -/
theorem checked_open (v : Table n) (ctx : F1.FirstContext (pre ++ (basis v tail).target))
    (src : Trace (pre ++ (Rigid.high :: tail)) g m a)
    (ok : SlotRecognition.traceOK (reader v tail) pre src = true)
    (wf : ∀ x ∈ g, HasKind (pre ++ (Rigid.high :: tail)) x .star)
    (declarations : ∀ x (mem : x ∈ g), SlotRecognition.accepts (reader v tail) pre (wf x mem) = true) :
    F1.Typable m :=
  open_typable v ctx src ok (fun x mem => (SlotRecognition.accepts_iff ..).mp (declarations x mem))


/-- A fresh live unary G cannot equal any member of a closed table. Hence the
source type H G in context G,H,tail has no representative for any such table. -/
theorem live_unary_outside (v : Table n) (tail : List Kind) :
    ¬ Fits (basis v tail) [Rigid.unary] (.app (.var 1) (.var 0)) .star := by
  have absent : ObservationSlots.slotIndex v.value (.var 0) = none := by
    unfold ObservationSlots.slotIndex
    apply List.find?_eq_none.mpr
    intro i _
    have ne : v.value i ≠ .var 0 := by
      intro eq
      have hk := v.kind i
      rw [eq] at hk
      cases hk with | var look => simp at look
    simp [ne]
  have hk : HasKind (Rigid.unary :: Rigid.high :: tail) (.app (.var 1) (.var 0)) .star :=
    .app (.var (i := 1) rfl) (.var rfl)
  intro fit
  have yes := (SlotRecognition.accepts_iff (reader v tail) [Rigid.unary] hk).mpr fit
  unfold SlotRecognition.accepts at yes
  rw [LocalKinding.key_of_normal hk (.app .var .var (fun _ _ h => by cases h)) .refl] at yes
  simp [reader,ObservationSlots.decode,absent] at yes

end FrontierResearch.Lowering.NeutralSlotLowering
