import TLCA12.PatternLayer

/-! At level zero, ordinary proper parameters suffice. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

theorem foldSub {f : V → Ty K} (s : KSub K W) (a : Shape V) :
    (a.fold (defaultTy K) Con.arr f).sub s =
      a.fold (defaultTy W) Con.arr (fun x => (f x).sub s) :=
  Shape.through (Con.sub s) Con.arr (fun _ _ => rfl) _ _

theorem foldFits {r : Nat} {f : V → Ty K} (h : ∀ v, (f v).Fits r) (a : Shape V) :
    (a.fold (defaultTy K) Con.arr f).Fits r := by
  induction a with
  | var v => exact h v
  | base => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | arr a b i j => exact ⟨i,j⟩

namespace Rules
variable (R : Rules V)

noncomputable def flat (xs : List V) (b : Bool) (v : V) : Ty (env .star xs) :=
  if R.sign v = b then (R.rhs v).fold (defaultTy _) Con.arr (name .star xs) else name .star xs v

noncomputable def map0 (xs : List V) (b : Bool) : KSub (env .star xs) (env .star xs) :=
  put (R.flat xs b) xs

theorem atName (fin : ∀ v, v ∈ xs) (b : Bool) (v : V) :
    (name .star xs v).sub (R.map0 xs b) = R.flat xs b v :=
  name.sub _ (fin v)

def Flat := ∀ v, (R.rhs v).All (fun w => R.sign w = R.sign v)

theorem flatSide (ok : R.Flat) (fin : ∀ v, v ∈ xs) (b : Bool) (v : V) (h : R.sign v = b) :
    (R.flat xs b v).sub (R.map0 xs (!b)) = (R.flat xs (!b) v).sub (R.map0 xs b) := by
  have e : R.flat xs (!b) v = name .star xs v := by simp [flat,h]
  rw [e,R.atName fin]
  simp only [flat,h,↓reduceIte]
  rw [foldSub]
  apply Shape.fold_congr (ok v)
  intro w hw
  rw [R.atName fin]
  simp [flat,hw,h]

theorem zero (ok : R.Flat) (fin : ∀ v, v ∈ xs) : Realizes R 0 := by
  have a (v : V) : (name .star xs v).Fits 0 := name.ok (i := .star) (Nat.le_refl 0) (fin v)
  refine ⟨env .star xs,name .star xs,R.map0 xs,env.ok (i := .star) _ (Nat.le_refl 0),a,?_,?_,?_⟩
  · intro b
    apply put.ok
    intro v
    unfold flat
    split
    · exact foldFits a _
    · exact a v
  · intro A
    rw [Con.sub_sub,Con.sub_sub]
    apply Con.sub_congr
    intro j z
    have e (v : V) : (R.flat xs true v).sub (R.map0 xs false) =
        (R.flat xs false v).sub (R.map0 xs true) := by
      cases h : R.sign v
      · exact (R.flatSide ok fin false v h).symm
      · exact R.flatSide ok fin true v h
    rw [show ((R.map0 xs true) z).sub (R.map0 xs false) = _ from put.square e xs z]
    exact .refl _
  · intro v
    rw [R.atName fin]
    simp only [flat,↓reduceIte]
    have e : (R.rhs v).fold (defaultTy _) Con.arr (name .star xs) =
        (R.rhs v).fold (defaultTy _) Con.arr
          (fun w => (name .star xs w).sub (R.map0 xs (!R.sign v))) := by
      apply Shape.fold_congr (ok v)
      intro w hw
      rw [R.atName fin]
      simp [flat,hw]
    rw [e]
    exact .refl _

end Rules
end TLCA12.Offset.Pattern
