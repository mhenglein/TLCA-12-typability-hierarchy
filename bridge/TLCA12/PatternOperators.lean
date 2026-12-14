import TLCA12.PatternFixed

/-! The two actions in the same finite kind context. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

abbrev Kinds (xs : List V) := env (arity xs .star) xs
noncomputable abbrev heads (xs : List V) := name (arity xs .star) xs

theorem kindsOk (xs : List V) : Bounded 1 (Kinds xs) :=
  env.ok xs (arity.bound _ (Nat.zero_le _))

namespace Rules
open Expr
variable (R : Rules V) (l : V → Nat)

noncomputable def op (xs : List V) (b : Bool) (v : V) : Con (Kinds xs) (arity xs .star) :=
  if R.sign v = b then code xs (heads xs) (R.action l b v) else heads xs v

noncomputable def subst (xs : List V) (b : Bool) : KSub (Kinds xs) (Kinds xs) :=
  put (R.op l xs b) xs

variable (fin : ∀ v, v ∈ xs)
include fin

theorem fits (b : Bool) : KSub.Fits 1 (R.subst l xs b) := by
  apply put.ok
  have h (v : V) : (heads xs v).Fits 1 := name.ok (arity.bound _ (Nat.zero_le _)) (fin v)
  intro v
  rw [op]
  split
  · exact code.ok h _
  · exact h _

theorem applyHead (b : Bool) (v : V) : (heads xs v).sub (R.subst l xs b) = R.op l xs b v :=
  name.sub _ (fin v)

theorem sameSide (b : Bool) (v : V) (h : R.sign v = b) :
    (R.op l xs b v).sub (R.subst l xs (!b)) = (R.op l xs (!b) v).sub (R.subst l xs b) := by
  have stay (w : V) (e : R.sign w = b) :
      (heads xs w).sub (R.subst l xs (!b)) = heads xs w := by
    rw [R.applyHead l fin]
    simp [op,e]
  have other : R.op l xs (!b) v = heads xs v := by simp [op,h]
  rw [other,R.applyHead l fin]
  simp only [op,h,↓reduceIte]
  exact code.fixed _ stay (R.uses l _ _ h)

theorem commutes : Commute (R.subst l xs true) (R.subst l xs false) := by
  intro A
  rw [Con.sub_sub,Con.sub_sub]
  apply Con.sub_congr
  intro j z
  have e (v : V) : (R.op l xs true v).sub (R.subst l xs false) =
      (R.op l xs false v).sub (R.subst l xs true) := by
    cases h : R.sign v
    · exact (R.sameSide l fin false v h).symm
    · exact R.sameSide l fin true v h
  rw [show ((R.subst l xs true) z).sub (R.subst l xs false) = _ from put.square e xs z]
  exact .refl _

end Rules
end TLCA12.Offset.Pattern
