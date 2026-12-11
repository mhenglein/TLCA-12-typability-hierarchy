import FrontierResearch.Lowering.IndependentProbeLowering

/-! Simultaneous first-order representation of arrow expressions. A coefficient
can be any proper Fω type in the original kind context. Its conversion-normal
arrow leaves are shared across every input, witness and output. -/
namespace FrontierResearch.Lowering.ArrowObservationAlgebra
open Problem5 Problem5.Omega ConversionCore FiniteClients DomainHeads GenericInterfaceSelectors

private theorem arr_eq (h : a = b) (j : c = d) : Ty.arr a c = Ty.arr b d := h ▸ j ▸ rfl

structure Value (ctx : List Kind) where
  raw : Ty
  kind : HasKind ctx raw .star
  normal : ConversionNormal.BetaNormal raw

def ofKind (h : HasKind ctx t .star) : Value ctx :=
  ⟨(ConversionKeys.key h).val, LocalKinding.key_kind h, (ConversionKeys.key h).property.1⟩

theorem toNormal (h : HasKind ctx t .star) : Conv t (ofKind h).raw :=
  (ConversionKeys.key h).property.2

def leaves : Ty → List Ty
  | .arr a b => leaves a ++ leaves b
  | t => [t]

def encode (table : List Ty) : Ty → Ty
  | .arr a b => .arr (encode table a) (encode table b)
  | t => .var (table.idxOf t)

def params (table : List Ty) := List.replicate table.length Kind.star

theorem leaf_kind (h : HasKind ctx t .star) : ∀ u ∈ leaves t, HasKind ctx u .star := by
  induction t with
  | arr l r il ir =>
    cases h with
    | arr hl hr =>
      intro u mem
      rcases List.mem_append.mp mem with hm | hm
      · exact il hl u hm
      · exact ir hr u hm
  | var | app | all | abs => simpa [leaves] using h

private theorem index_kind (h : t ∈ table) : F1.HasKind (params table) (.var (table.idxOf t)) .star :=
  .var (by simp [params, List.idxOf_lt_length_iff.mpr h])

theorem encode_kind {table : List Ty} (covered : leaves t ⊆ table) :
    F1.HasKind (params table) (encode table t) .star := by
  induction t with
  | arr l r il ir =>
    exact .arr (il (fun _ h => covered (List.mem_append_left _ h)))
      (ir (fun _ h => covered (List.mem_append_right _ h)))
  | var | app | all | abs => exact index_kind (covered (.head _))

private theorem slot_value (h : t ∈ table) : prefixSub table (table.idxOf t) = t := by
  let i : Fin table.length := ⟨_, List.idxOf_lt_length_iff.mpr h⟩
  have got := prefixSub_map_get id table i
  simpa [i, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)] using got

theorem recover (covered : leaves t ⊆ table) : (encode table t).subst (prefixSub table) = t := by
  induction t with
  | arr l r il ir =>
    exact arr_eq (il (fun _ h => covered (List.mem_append_left _ h)))
      (ir (fun _ h => covered (List.mem_append_right _ h)))
  | var | app | all | abs => exact slot_value (covered (.head _))

theorem arguments (proper : ∀ t ∈ table, HasKind ctx t .star) : Arguments ctx (params table) table := by
  induction table with
  | nil => exact .nil
  | cons t ts ih =>
    exact .cons (proper _ (.head _)) (ih (fun u mem => proper u (.tail _ mem)))

/-- Finite terms built from arguments, arrows and unrestricted proper coefficients. -/
inductive Form (ctx : List Kind) (n : Nat) where
  | arg (i : Fin n)
  | coeff (c : Value ctx)
  | arr (left right : Form ctx n)

def Form.run (f : Form ctx n) (v : Fin n → Ty) (coefficient : Ty → Ty := id) : Ty :=
  match f with
  | .arg i => v i
  | .coeff c => coefficient c.raw
  | .arr l r => .arr (l.run v coefficient) (r.run v coefficient)

def Form.constants : Form ctx n → List Ty
  | .arg _ => []
  | .coeff c => leaves c.raw
  | .arr l r => l.constants ++ r.constants

theorem Form.constants_proper (f : Form ctx n) : ∀ t ∈ f.constants, HasKind ctx t .star := by
  induction f with
  | arg => simp [constants]
  | coeff c => exact leaf_kind c.kind
  | arr l r il ir =>
    intro t h
    exact (List.mem_append.mp h).elim (il t) (ir t)

theorem Form.run_normal (f : Form ctx n) (normal : ∀ i, ConversionNormal.BetaNormal (v i)) :
    ConversionNormal.BetaNormal (f.run v) := by
  induction f with
  | arg i => exact normal i
  | coeff c => exact c.normal
  | arr _ _ l r => exact .arr l r

theorem Form.run_kind (f : Form ctx n) (proper : ∀ i, HasKind ctx (v i) .star) :
    HasKind ctx (f.run v) .star := by
  induction f with
  | arg i => exact proper i
  | coeff c => exact c.kind
  | arr _ _ l r => exact .arr l r

/-- Replacing leaves commutes with every arrow expression. No condition on
the argument types or the size of their arrow trees is required here. -/
theorem Form.encode_run (f : Form ctx n) (table : List Ty) (v : Fin n → Ty) :
    encode table (f.run v) = f.run (fun i => encode table (v i)) (encode table) := by
  induction f with
  | arg | coeff => rfl
  | arr _ _ l r => exact arr_eq l r

private def shifted (n : Nat) (t : Ty) := t.rename (n + ·)

def Form.realize (f : Form ctx n) (coefficient : Ty → Ty) : Ty :=
  abstractArgs n (f.run (fun i => .var i.val) (fun t => shifted n (coefficient t)))

def Form.low (f : Form ctx n) (table : List Ty) : Ty := f.realize (encode table)

theorem Form.low_kind (f : Form ctx n) (covered : f.constants ⊆ table) :
    F1.HasKind (params table) (f.low table) (arrows n .star) := by
  apply abstract_kind
  induction f with
  | arg i => exact .var (by simp [List.getElem?_append, i.isLt])
  | coeff c =>
    apply F1.Boundary.kind_rename (encode_kind covered)
    intro i k h
    simpa [List.getElem?_append] using h
  | arr l r il ir =>
    exact .arr (il (fun _ h => covered (List.mem_append_left _ h)))
      (ir (fun _ h => covered (List.mem_append_right _ h)))

private theorem prefix_tail (xs : List Ty) (i : Nat) :
    prefixSub xs (xs.length + i) = .var i := by
  induction xs with
  | nil => simp [prefixSub]
  | cons t ts ih => simpa [prefixSub, Nat.succ_add] using ih

private theorem shifted_fill (t : Ty) (xs : List Ty) :
    (shifted xs.length t).subst (prefixSub xs) = t := by
  unfold shifted
  rw [tySR, show (fun i => prefixSub xs (xs.length + i)) = Ty.var from funext (prefix_tail xs),tyIdentity]

theorem Form.realize_at (f : Form ctx n) (coefficient : Ty → Ty) (v : Fin n → Ty) :
    Conv (applyVector (f.realize coefficient) v) (f.run v coefficient) := by
  have red := apply_abstract (List.ofFn v) (f.run (fun i => .var i.val)
    (fun t => shifted n (coefficient t)))
  rw [List.length_ofFn] at red
  apply red.trans
  suffices eq : (f.run (fun i => .var i.val) (fun t => shifted n (coefficient t))).subst
      (prefixSub (List.ofFn v)) = f.run v coefficient by exact eq ▸ Conv.refl
  clear red
  induction f with
  | arg i => exact LocalColumns.atIndex_eq v i
  | coeff c => simpa only [Form.run, List.length_ofFn] using shifted_fill (coefficient c.raw) (List.ofFn v)
  | arr _ _ l r => exact arr_eq l r

theorem Form.low_at (f : Form ctx n) (table : List Ty) (v : Fin n → Ty) :
    Conv (applyVector (f.low table) v) (f.run v (encode table)) :=
  f.realize_at (encode table) v

theorem Form.run_congr (f : Form ctx n) (eq : ∀ i, Conv (u i) (v i)) :
    Conv (f.run u) (f.run v) := by
  induction f with
  | arg i => exact eq i
  | coeff => exact .refl
  | arr _ _ l r => exact .arr l r

/-- One table represents all the supplied values and all the constructors.
Its variables instantiate back to proper Fω types in the original context.
Each constructor action commutes with the same representation. -/
theorem finite_table (values : List (Value ctx)) (forms : List (Form ctx n)) :
    ∃ table : List Ty, Arguments ctx (params table) table ∧
      (∀ t ∈ values, F1.HasKind (params table) (encode table t.raw) .star ∧
        (encode table t.raw).subst (prefixSub table) = t.raw) ∧
      (∀ f ∈ forms, F1.HasKind (params table) (f.low table) (arrows n .star) ∧
        ∀ v : Fin n → Ty, Conv (applyVector (f.low table) (fun i => encode table (v i)))
          (encode table (f.run v))) := by
  let table := (values.flatMap (fun t => leaves t.raw)) ++ forms.flatMap Form.constants
  have proper : ∀ t ∈ table, HasKind ctx t .star := by
    intro t ht
    rcases List.mem_append.mp ht with inValues | inForms
    · obtain ⟨u,_,mem⟩ := List.mem_flatMap.mp inValues
      exact leaf_kind u.kind t mem
    · obtain ⟨f,_,mem⟩ := List.mem_flatMap.mp inForms
      exact f.constants_proper t mem
  refine ⟨table,arguments proper,?_,?_⟩
  · intro t ht
    have allLeaves : leaves t.raw ⊆ table := fun _ h => List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t,ht,h⟩)
    exact ⟨encode_kind allLeaves,recover allLeaves⟩
  · intro f hf
    have allLeaves : f.constants ⊆ table := fun _ h => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨f,hf,h⟩)
    exact ⟨f.low_kind allLeaves,fun v => (f.encode_run table v).symm ▸
      f.low_at table (fun i => encode table (v i))⟩

end FrontierResearch.Lowering.ArrowObservationAlgebra
