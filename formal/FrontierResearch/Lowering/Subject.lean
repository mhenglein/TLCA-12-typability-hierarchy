import FrontierResearch.Problem5.Syntax

/-! Capture-avoiding term substitution and ordinary beta reduction of raw
Curry-style subjects. Type-level conversion uses a separate syntax. -/
namespace FrontierResearch.Lowering.Subject

open Problem5

def rename (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | .lam m => .lam (rename (upRen r) m)
  | .app f u => .app (rename r f) (rename r u)

def lift (s : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => rename Nat.succ (s i)

def subst (s : Nat → Term) : Term → Term
  | .var i => s i
  | .lam m => .lam (subst (lift s) m)
  | .app f u => .app (subst s f) (subst s u)

def one (u : Term) : Nat → Term
  | 0 => u
  | i+1 => .var i

def inst (body arg : Term) : Term := subst (one arg) body

/-- Contract exactly one beta redex at the root. -/
def rootBeta : Term → Option Term
  | .app (.lam body) arg => some (inst body arg)
  | _ => none

/-- One beta contraction, allowed at any position. -/
inductive Step : Term → Term → Prop where
  | beta (body arg : Term) : Step (.app (.lam body) arg) (inst body arg)
  | lam : Step m n → Step (.lam m) (.lam n)
  | left : Step f g → Step (.app f u) (.app g u)
  | right : Step u v → Step (.app f u) (.app f v)

inductive Steps : Term → Term → Prop where
  | refl (m : Term) : Steps m m
  | cons : Step m n → Steps n u → Steps m u

theorem Steps.trans (l : Steps m n) (r : Steps n u) : Steps m u := by
  induction l with
  | refl => exact r
  | cons step _ ih => exact .cons step (ih r)

theorem Steps.under_lam (h : Steps m n) : Steps (.lam m) (.lam n) := by
  induction h with
  | refl => exact .refl _
  | cons step _ ih => exact .cons (.lam step) ih

theorem Steps.under_app (hf : Steps f g) (hu : Steps u v) : Steps (.app f u) (.app g v) := by
  have right : Steps (.app g u) (.app g v) := by
    induction hu with
    | refl => exact .refl _
    | cons step _ ih => exact .cons (.right step) ih
  induction hf with
  | refl => exact right
  | cons step _ ih => exact .cons (.left step) (ih right)

theorem rename_id (m : Term) : rename id m = m := by
  have shift : upRen id = id := by funext i; cases i <;> rfl
  induction m with
  | var => rfl
  | lam m ih => simp [rename, shift, ih]
  | app f u hf hu => simp [rename, hf, hu]

end FrontierResearch.Lowering.Subject
