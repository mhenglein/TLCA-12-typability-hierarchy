import TLCA12.SchemeTrace

/-!
Two incompatible words have a first mismatch. Their remaining parts
define one equation on every common left extension.
-/
namespace TLCA12.Offset.Rejoin
open Scheme

variable {X : Type} {u v : List X}

structure Fork (X : Type) where
  a : X
  b : X
  l : List X
  r : List X
  ne : a ≠ b
  le : l.length ≤ r.length

namespace Fork

def left (f : Fork X) := f.a :: f.l
def right (f : Fork X) := f.b :: f.r

theorem split (h : ¬ Comparable u v) :
    ∃ (f : Fork X) (p : List X),
      (u = p ++ f.left ∧ v = p ++ f.right) ∨ (v = p ++ f.left ∧ u = p ++ f.right) := by
  induction u generalizing v with
  | nil => exact (h (.inl List.nil_prefix)).elim
  | cons a u ih =>
    cases v with
    | nil => exact (h (.inr List.nil_prefix)).elim
    | cons b v =>
      by_cases e : a = b
      · subst b
        obtain ⟨f,p,hp⟩ := ih (v := v) (by simpa [Comparable,List.cons_prefix_cons] using h)
        exact ⟨f,a::p,by simpa using hp⟩
      · cases Nat.le_total u.length v.length with
        | inl le => exact ⟨⟨a,b,u,v,e,le⟩,[],.inl ⟨rfl,rfl⟩⟩
        | inr le => exact ⟨⟨b,a,v,u,Ne.symm e,le⟩,[],.inr ⟨rfl,rfl⟩⟩

variable (f : Fork X)

/-- The level is nondecreasing under prepending. Every generating
equation raises it by exactly one, including the equal-length case. -/
noncomputable def flag (w : List X) : Nat := by
  classical
  exact if f.right <:+ w then 1 else 0

noncomputable def level (w : List X) :=
  if f.l.length = f.r.length then 2*w.length + f.flag w
  else w.length / (f.r.length - f.l.length)

theorem small (w : List X) : f.flag w ≤ 1 := by
  unfold flag
  split <;> decide

theorem mono (a : X) (w : List X) : f.level w ≤ f.level (a::w) := by
  simp only [level,List.length_cons]
  split
  · have := f.small w
    omega
  · exact Nat.div_le_div_right (Nat.le_succ _)

theorem base : f.level [] = 0 := by
  simp [level,flag,right]

theorem unit (p : List X) : f.level (p ++ f.right) = f.level (p ++ f.left) + 1 := by
  unfold level
  split
  next he =>
    have n : ¬ f.right <:+ p ++ f.left := by
      rintro ⟨q,h⟩
      have sz := congrArg List.length h
      simp [left,right,he] at sz
      have e := List.append_inj_right h sz
      exact f.ne (List.cons.inj e).1.symm
    have y : f.right <:+ p ++ f.right := ⟨_,rfl⟩
    simp only [flag,ite_eq_left y,ite_eq_right n]
    simp [left,right,he]
  next ne =>
    have lt := Nat.lt_of_le_of_ne f.le ne
    have pos : 0 < f.r.length - f.l.length := by omega
    have e : (p ++ f.right).length = (p ++ f.left).length + (f.r.length - f.l.length) := by
      simp only [List.length_append,left,right,List.length_cons]
      omega
    rw [e,Nat.add_div_right _ pos]

end Fork
end TLCA12.Offset.Rejoin
