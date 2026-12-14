import TLCA12.PatternSmall

/-! A repeated receiving hole forces equality after the sending action.
The only possible failure for these small inputs is an occurs check. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}
namespace Small
open Form

theorem repeated {w x y z : X}
    (h : Solvable [(.arr (.arr (.hole w) (.hole x)) (.hole y),.arr (.hole z) (.hole z))] r) :
    y ≠ w ∧ y ≠ x := by
  obtain ⟨K,f,s,t,_,_,_,_,_,u⟩ := h
  obtain ⟨l,g⟩ := arrow.mp (u _ _ List.mem_cons_self)
  have e : (Con.arr ((f w).sub s) ((f x).sub s)).Conv ((f y).sub s) := l.trans g.symm
  have m := congrArg Spine.height (Spine.nf_eq e)
  rw [Spine.nf_arr,Spine.height] at m
  constructor <;> intro b <;> subst y <;> omega

theorem realize {w x y : X} (a : y ≠ w) (b : y ≠ x) (z : X) :
    Solvable [(.arr (.arr (.hole w) (.hole x)) (.hole y),.arr (.hole z) (.hole z))] 0 := by
  classical
  let U : Ty [.star] := .var .top
  let D := Con.arr U U
  let f (v : X) : Ty [.star] := if y = v then D else U
  have du : U.Fits 0 := Nat.le_refl _
  have dd : D.Fits 0 := ⟨du,du⟩
  have ok (v) : (f v).Fits 0 := by unfold f; split; exact dd; exact du
  let t : KSub [.star] [.star] := fun ⦃_⦄ v =>
    match v with
    | .top => if y = z then U else D
    | .old e => nomatch e
  refine right (t := t) ?_ ok ?_ ?_
  · intro j h
    obtain rfl := List.mem_singleton.mp h
    exact Nat.le_refl _
  · intro i v _
    cases v with
    | top =>
      change Con.Fits 0 (if y = z then U else D)
      split; exact du; exact dd
    | old e => cases e
  · have e : (f z).sub t = D := by
      by_cases h : y = z
      · have a : f z = D := by simp [f,h]
        rw [a]
        change Con.arr (if y = z then U else D) (if y = z then U else D) = D
        simp [h,D]
      · have u : f z = U := by simp [f,h]
        rw [u]
        change (if y = z then U else D) = D
        simp [h]
    change Con.arr (Con.arr (f w) (f x)) (f y) = Con.arr ((f z).sub t) ((f z).sub t)
    rw [e]
    simp [f,a,b,D]

theorem triple {u v w x y : X}
    (h : Solvable [(.arr (.arr (.hole w) (.hole x)) (.hole y),.arr (.hole u) (.hole v))] r) :
    Solvable [(.arr (.arr (.hole w) (.hole x)) (.hole y),.arr (.hole u) (.hole v))] 0 := by
  by_cases e : u = v
  · subst u
    exact realize (repeated h).1 (repeated h).2 _
  · exact linear e _ _

end Small

end Pairs
end TLCA12.Offset.Pattern
