import FrontierResearch.Lowering.TransportFamilyRead

/-! A carried interface records the source input of each reserved column.
Substitution updates these inputs without changing their number or order.
Ordinary types retain the first-order projection, including open g X. -/
namespace FrontierResearch.Lowering.GenericInterface

open Problem5 Problem5.Omega ConversionNormal ConversionKeys LocalKinding LocalProjection
open FiniteClients LocalColumns
open Finite (SlotExpr)

private theorem arr_eq (ha : a = c) (hb : b = d) : Ty.arr a b = .arr c d := ha ▸ hb ▸ rfl

inductive Form where
  | atom (original image : Ty)
  | arr (dom cod : Form)
  | all (q : Kind) (body : Form)
  | family {labels : List Ty} (inputs : Fin labels.length → Ty) (pattern : SlotExpr labels)

def Form.source : Form → Ty
  | .atom a _ => a
  | .arr a b => .arr a.source b.source
  | .all q b => .all q b.source
  | .family v e => TransportFamily.scheme v e

def Form.target : Form → Ty
  | .atom _ a => a
  | .arr a b => .arr a.target b.target
  | .all q b => .all (cut q) b.target
  | @Form.family xs _ e => lowScheme xs e

/-- Source and target substitutions may have different witnesses. The type
of a reserved family depends only on its original pattern. -/
def Form.sub (s t : Nat → Ty) : Form → Form
  | .atom a b => .atom (a.subst s) (b.subst t)
  | .arr a b => .arr (a.sub s t) (b.sub s t)
  | .all q b => .all q (b.sub (liftSub s) (liftSub t))
  | .family v e => .family (fun i => (v i).subst s) e

theorem Form.source_sub (a : Form) (s t : Nat → Ty) :
    (a.sub s t).source = a.source.subst s := by
  induction a generalizing s t with
  | atom => rfl
  | arr _ _ ia ib => exact arr_eq (ia _ _) (ib _ _)
  | all q _ ih => exact congrArg (Ty.all q) (ih _ _)
  | family v e => exact (TransportFamily.scheme_sub s v e).symm

theorem Form.target_sub (a : Form) (s t : Nat → Ty) :
    (a.sub s t).target = a.target.subst t := by
  induction a generalizing s t with
  | atom => rfl
  | arr _ _ ia ib => exact arr_eq (ia _ _) (ib _ _)
  | all q _ ih => exact congrArg (Ty.all (cut q)) (ih _ _)
  | family v e => exact (Shared.closed_sub (TransportFamily.target_kind e) t).symm

def Form.shift (a : Form) := a.sub (fun i => .var (i+1)) (fun i => .var (i+1))

theorem Form.shift_source (a : Form) : a.shift.source = a.source.rename Nat.succ := by
  rw [Form.shift, Form.source_sub, substVarRename]

theorem Form.shift_target (a : Form) : a.shift.target = a.target.rename Nat.succ := by
  rw [Form.shift, Form.target_sub, substVarRename]

def Form.shiftBy : Nat → Form → Form
  | 0, a => a
  | n+1, a => (a.shiftBy n).shift

theorem Form.shiftBy_source (n : Nat) (a : Form) : (a.shiftBy n).source = renameDepth n a.source := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Form.shiftBy, Form.shift_source, ih]; rfl

theorem Form.shiftBy_target (n : Nat) (a : Form) : (a.shiftBy n).target = renameDepth n a.target := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Form.shiftBy, Form.shift_target, ih]; rfl

/-- At a declaration, discover open families from the normal source. A
use may keep this representation after substituting an ordinary parameter. -/
def parse (d : List Kind) : Ty → Form
  | .arr a b => .arr (parse d a) (parse d b)
  | .all q b => match TransportFamilyRead.read d (.all q b) with
    | some z => .family z.inputs.get z.pattern
    | none => .all q (parse (q :: d) b)
  | a => .atom a (raw d a)

theorem parse_source (a : Ty) (d : List Kind) : (parse d a).source = a := by
  induction a generalizing d with
  | arr a b ia ib => exact arr_eq (ia d) (ib d)
  | all q b ih =>
    simp only [parse]
    cases hit : TransportFamilyRead.read d (.all q b) with
    | some z => exact (TransportFamilyRead.read_sound hit).symm
    | none => exact congrArg (Ty.all q) (ih _)
  | var | abs | app => rfl

theorem parse_kind (h : HasKind d a k) : F1.HasKind (d.map cut) (parse d a).target (cut k) := by
  induction h with
  | var hv => exact raw_kind (.var hv)
  | arr _ _ ia ib => exact .arr ia ib
  | @all q d b _ ih =>
    simp only [parse]
    cases TransportFamilyRead.read d (.all q b) with
    | some z => exact TransportFamily.target_kind z.pattern
    | none => exact .all ih
  | abs h _ => exact raw_kind (.abs h)
  | app f a _ _ => exact raw_kind (.app f a)

def ofKind (h : HasKind d a k) := parse d (key h).val

theorem ofKind_source (h : HasKind d a k) : Conv a (ofKind h).source := by
  rw [ofKind, parse_source]
  exact (key h).property.2

theorem ofKind_kind (h : HasKind d a k) : F1.HasKind (d.map cut) (ofKind h).target (cut k) :=
  parse_kind (key_kind h)

theorem ofKind_conv (ha : HasKind d a k) (hb : HasKind d b j) (c : Conv a b) :
    ofKind ha = ofKind hb := congrArg (parse d) ((key_eq_iff ha hb).mpr c)

def inspect (d : List Kind) (a : Ty) : Form :=
  if h : ProducersReadback.infer d a = some .star then ofKind (ProducersReadback.infer_iff.mp h)
  else .atom a Rigid.unitTy

theorem inspect_of_kind (h : HasKind d a .star) : inspect d a = ofKind h := by
  simp only [inspect, ProducersReadback.infer_iff.mpr h, ↓reduceDIte]

theorem inspect_kind (d : List Kind) (a : Ty) : F1.HasKind (d.map cut) (inspect d a).target .star := by
  unfold inspect
  split
  next h => exact ofKind_kind (ProducersReadback.infer_iff.mp h)
  next => exact .all (.arr (.var rfl) (.var rfl))

theorem inspect_source (d : List Kind) (a : Ty) : Conv a (inspect d a).source := by
  unfold inspect
  split
  next h => exact ofKind_source (ProducersReadback.infer_iff.mp h)
  next => exact .refl

def fillForms {xs : List Ty} (rows : Fin xs.length → Form) (n : Nat) : SlotExpr xs → Form
  | .slot i => (rows i).shiftBy n
  | .arr a b => .arr (fillForms rows n a) (fillForms rows n b)
  | .all b => .all .star (fillForms rows (n+1) b)

theorem fill_target {xs : List Ty} (rows : Fin xs.length → Form) (n : Nat) (e : SlotExpr xs) :
    (fillForms rows n e).target = fill (atIndex (fun i => (rows i).target)) n e := by
  induction e generalizing n with
  | slot i => simp only [fillForms, fill, atIndex_eq, Form.shiftBy_target]
  | arr _ _ ia ib => exact arr_eq (ia n) (ib n)
  | all _ ih => exact congrArg (Ty.all .star) (ih _)

theorem fill_source {xs : List Ty} (rows : Fin xs.length → Form) (n : Nat) (e : SlotExpr xs) :
    (fillForms rows n e).source = fill (atIndex (fun i => (rows i).source)) n e := by
  induction e generalizing n with
  | slot i => simp only [fillForms, fill, atIndex_eq, Form.shiftBy_source]
  | arr _ _ ia ib => exact arr_eq (ia n) (ib n)
  | all _ ih => exact congrArg (Ty.all .star) (ih _)

/-- A high call reads each actual output as a new interface. That output
can itself carry a family through later ordinary substitutions. -/
def instanceForm {xs : List Ty} (d : List Kind) (f : Ty) (v : Fin xs.length → Ty) (e : SlotExpr xs) :=
  fillForms (fun i => inspect d (.app f (v i))) 0 e

theorem instance_typing {xs : List Ty} (v : Fin xs.length → Ty) (e : SlotExpr xs)
    (h : F1.HasType (d.map cut) g m (lowScheme xs e)) (f : Ty) :
    F1.HasType (d.map cut) g m (instanceForm d f v e).target := by
  let rows (i : Fin xs.length) := inspect d (.app f (v i))
  let vals := List.ofFn (fun i => (rows i).target)
  have kinds : ∀ a ∈ vals, F1.HasKind (d.map cut) a .star := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact inspect_kind d _
  have inst := closeSlots_inst h vals (by simp [vals]) kinds
  rw [instanceForm, fill_target]
  exact (first_subst_fill_at e (prefixSub vals) 0) ▸ inst

end FrontierResearch.Lowering.GenericInterface
