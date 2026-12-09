import FrontierResearch.Lowering.LocalShared

/-! Translate an entire term interface, including arrows whose inputs and
outputs are finite high schemes. The reader is applied to normalized source
types. Its only obligation is that it returns the very source type it read. -/
namespace FrontierResearch.Lowering.TransportShape

open Problem5 Problem5.Omega LocalShared LocalKinding LocalProjection
open ConversionCore ConversionNormal ConversionKeys
open ProducersSyntax (omega_rename)

structure Reader where
  read : Ty → Option Spec
  exact_source : ∀ {n z}, read n = some z → n = z.source

private theorem closed_source (z : Spec) (r : Nat → Nat) : z.source.rename r = z.source := by
  rw [← substVarRename]
  exact Shared.closed_omega_sub (z.source_kind (d := [])) _

private theorem closed_target (z : Spec) (r : Nat → Nat) : z.target.rename r = z.target := by
  rw [← substVarRename]
  exact Shared.closed_sub (z.target_kind (d := [])) _

/-- Weakening cannot turn an open type into a recognized closed scheme. -/
theorem read_rename (R : Reader) (n : Ty) (r l : Nat → Nat) (inv : ∀ i, l (r i) = i) :
    R.read (n.rename r) = R.read n := by
  cases h : R.read n with
  | some z => rw [R.exact_source h, closed_source, ← R.exact_source h, h]
  | none =>
    cases hr : R.read (n.rename r) with
    | none => rfl
    | some z =>
      have back := congrArg (Ty.rename l) (R.exact_source hr)
      rw [tyRR, show (fun i => l (r i)) = id from funext inv, renameId, closed_source] at back
      have forward : n.rename r = n := by rw [back, closed_source]
      rw [forward, h] at hr
      contradiction

theorem read_star (R : Reader) (b : Ty) : R.read (.all .star b) = none := by
  cases h : R.read (.all .star b) with
  | none => rfl
  | some z => cases R.exact_source h

/-- Ordinary arrows expose their full interface. A universal source type can
bind several target variables. Other constructor expressions retain the
ordinary local projection. -/
def shape (R : Reader) (d : List Kind) : Ty → Ty
  | .arr a b => .arr (shape R d a) (shape R d b)
  | .all q b => match R.read (.all q b) with
    | some z => z.target
    | none => .all (cut q) (shape R (q :: d) b)
  | a => raw d a

theorem shape_kind (R : Reader) (h : HasKind d a k) :
    F1.HasKind (d.map cut) (shape R d a) (cut k) := by
  induction h with
  | var hv => exact raw_kind (.var hv)
  | arr _ _ ia ib => exact .arr ia ib
  | @all q d b _ ih =>
    simp only [shape]
    cases R.read (.all q b) with
    | none => exact .all ih
    | some z => exact z.target_kind
  | abs hb _ => exact raw_kind (.abs hb)
  | app hf ha _ _ => exact raw_kind (.app hf ha)

private theorem lift_inv {r l : Nat → Nat} (inv : ∀ i, l (r i) = i) :
    ∀ i, upRen l (upRen r i) = i
  | 0 => rfl
  | i+1 => congrArg Nat.succ (inv i)

private theorem lift_env {q : Kind} {r : Nat → Nat}
    (env : ∀ {i k}, d[i]? = some k → e[r i]? = some k) :
    ∀ {i k}, (q :: d)[i]? = some k → (q :: e)[upRen r i]? = some k := by
  intro i k hi
  cases i with
  | zero => exact hi
  | succ i => exact env hi

theorem shape_rename (R : Reader) (h : HasKind d t k) {r l : Nat → Nat}
    (env : ∀ {i k}, d[i]? = some k → e[r i]? = some k) (inv : ∀ i, l (r i) = i) :
    shape R e (t.rename r) = (shape R d t).rename r := by
  induction h generalizing e r l with
  | var => rfl
  | arr _ _ ia ib => simp only [Ty.rename, shape, ia env inv, ib env inv]
  | @all q d b _ ih =>
    have atAll := read_rename R (.all q b) r l inv
    simp only [Ty.rename] at atAll
    simp only [Ty.rename, shape, atAll]
    cases R.read (.all q b) with
    | none => exact congrArg (Ty.all (cut q)) (ih (lift_env env) (lift_inv inv))
    | some z => exact (closed_target z r).symm
  | abs hb _ => exact raw_rename (.abs hb) env
  | app hf ha _ _ => exact raw_rename (.app hf ha) env

def translate (R : Reader) (h : HasKind d t k) : Ty := shape R d (key h).val

theorem translate_kind (R : Reader) (h : HasKind d t k) :
    F1.HasKind (d.map cut) (translate R h) (cut k) := shape_kind R (key_kind h)

theorem translate_conv (R : Reader) (ha : HasKind d a k) (hb : HasKind d b j) (c : Conv a b) :
    translate R ha = translate R hb := congrArg (shape R d) ((key_eq_iff ha hb).mpr c)

theorem translate_arr (R : Reader) (ha : HasKind d a .star) (hb : HasKind d b .star) :
    translate R (.arr ha hb) = .arr (translate R ha) (translate R hb) := by
  unfold translate
  rw [key_arr ha hb]
  rfl

def atBinder (R : Reader) (hb : HasKind (q :: d) b .star) := R.read (.all q (key hb).val)

theorem translate_all (R : Reader) (h : HasKind (q :: d) b .star) :
    translate R (.all h) = match atBinder R h with
      | some z => z.target
      | none => .all (cut q) (translate R h) := by
  unfold translate atBinder
  rw [key_all h]
  rfl

theorem translate_star (R : Reader) (h : HasKind (.star :: d) b .star) :
    translate R (.all h) = .all .star (translate R h) := by
  rw [translate_all, atBinder, read_star]
  rfl

theorem translate_rename (R : Reader) (h : HasKind d t k) {r l : Nat → Nat}
    (env : ∀ {i k}, d[i]? = some k → e[r i]? = some k) (inv : ∀ i, l (r i) = i) :
    translate R (omega_rename h env) = (translate R h).rename r := by
  unfold translate
  rw [key_of_normal _ (normalRename (key h).property.1 r) (convRename (key h).property.2 r)]
  exact shape_rename R (key_kind h) env inv

end FrontierResearch.Lowering.TransportShape
