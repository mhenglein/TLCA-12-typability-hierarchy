import TLCA12.PatternOperators

/-! One syntactic application of a substitution realizes expansion at all
operation heads. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

noncomputable def ty (xs : List V) (a : Expr V) :=
  draw xs (heads xs) (fun _ => defaultTy _) a

theorem ty.ok (fin : ∀ v, v ∈ xs) (a : Expr V) : (ty xs a).Fits 1 :=
  draw.ok (p := fun _ => defaultTy (Kinds xs)) (g := heads xs) (fun v => name.ok (arity.bound _ (Nat.zero_le _)) (fin v))
    (fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩) a

namespace Rules
open Expr
variable (R : Rules V) (l : V → Nat) (fin : ∀ v, v ∈ xs)
include fin

theorem compute (b : Bool) (a : Expr V) :
    ((ty xs a).sub (R.subst l xs b)).Conv (ty xs (Expr.act (R.action l b) a)) := by
  induction a with
  | arg v | ground => exact .refl _
  | arr a c i j => exact .arr i j
  | call v f ih =>
    let q (w) := Expr.act (R.action l b) (f w)
    change ((apps (i := .star) (fun w => ty xs (f w)) xs (heads xs v)).sub _).Conv _
    rw [apps.sub,R.applyHead l fin]
    refine (apps.conv ih (.refl (R.op l xs b v))).trans ?_
    by_cases h : R.sign v = b
    · rw [op,show (if R.sign v = b then code xs (heads xs) (R.action l b v) else heads xs v)
          = code xs (heads xs) (R.action l b v) by simp [h]]
      rw [Expr.act,ty,draw.fill]
      exact code.beta fin (fun w => ty xs (q w)) _
    · have fx : R.action l b v = keep v := by simp [action,h]
      rw [actCall _ fx]
      simp only [op,h,↓reduceIte]
      exact .refl _

end Rules
end TLCA12.Offset.Pattern
