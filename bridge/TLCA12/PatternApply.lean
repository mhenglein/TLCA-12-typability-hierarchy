import TLCA12.SpanTestSlots
import TLCA12.PatternCheck

/-! One proper argument for each entry of a finite list. The first
entry is applied last and corresponds to the nearest binder. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

def arity : List V → Kind → Kind
  | [],i => i
  | _::xs,i => arity xs (.arr .star i)

theorem arity.bound (xs : List V) (h : i.order ≤ 1) : (arity xs i).order ≤ 1 := by
  induction xs generalizing i with
  | nil => exact h
  | cons x xs ih => exact ih (Nat.max_le.mpr ⟨Nat.le_refl _,h⟩)

def apps {i : Kind} (p : V → Ty K) : (xs : List V) → Con K (arity xs i) → Con K i
  | [],f => f
  | x::xs,f => .ap (apps (i := .arr .star i) p xs f) (p x)

def lambdas {i : Kind} : (xs : List V) → Con (kinds xs ++ K) i → Con K (arity xs i)
  | [],a => a
  | _::xs,a => lambdas xs (.lam a)

theorem apps.ok (h : i.order ≤ 1) {p : V → Ty K} (a : ∀ x, (p x).Fits 1)
    (f : Con K (arity xs i)) (b : f.Fits 1) : (apps p xs f).Fits 1 := by
  induction xs generalizing i with
  | nil => exact b
  | cons x xs ih =>
    have d : (Kind.arr .star i).order ≤ 1 := Nat.max_le.mpr ⟨Nat.le_refl _,h⟩
    exact ⟨ih (i := .arr .star i) d _ b,a x⟩

theorem lambdas.ok (h : i.order ≤ 1) {a : Con (kinds xs ++ K) i}
    (b : a.Fits 1) : (lambdas xs a).Fits 1 := by
  induction xs generalizing i with
  | nil => exact b
  | cons x xs ih =>
    have d : (Kind.arr .star i).order ≤ 1 := Nat.max_le.mpr ⟨Nat.le_refl _,h⟩
    exact ih (i := .arr .star i) (a := .lam a) d ⟨d,b⟩

theorem apps.sub (u : KSub K W) (p : V → Ty K) (f : Con K (arity xs i)) :
    (apps p xs f).sub u = apps (fun x => (p x).sub u) xs (f.sub u) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun g => Con.ap g ((p x).sub u)) (ih (i := .arr .star i) f)

theorem apps.conv {p q : V → Ty K} {f g : Con K (arity xs i)}
    (h : ∀ v, (p v).Conv (q v)) (e : f.Conv g) : (apps p xs f).Conv (apps q xs g) := by
  induction xs generalizing i with
  | nil => exact e
  | cons x xs ih => exact .ap (ih (i := .arr .star i) e) (h x)

theorem lambdas.sub (u : KSub K W) (f : Con (kinds xs ++ K) i) :
    (lambdas xs f).sub u = lambdas xs (f.sub (extend u (kinds xs))) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => exact ih (.lam f)

end TLCA12.Offset.Pattern
