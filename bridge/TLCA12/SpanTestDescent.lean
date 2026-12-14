import TLCA12.SpanTestFailure

/-! On a return to a failing variable the distance to its threshold must strictly decrease. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

theorem Cut.self {x : X} (h : Directed w (leaf x)) (e : M < j) :
    Cut w M (leaf x) j := by
  refine ⟨(x,j),h,e,?_⟩
  dsimp
  rw [Int.sub_self]
  exact Loc.refl _ _

structure Lost (w : Pair X) (M : Int) where
  x : X
  i : Int
  j : Int
  bad : Bad w M (leaf x) i j

namespace Lost

def Desc (u v : Lost w M) :=
  ∃ k p, p ≠ [] ∧ Loc w (leaf u.x) k p (leaf v.x) ∧ v.i = u.i+k ∧ v.j = u.j+k

theorem next (u : Lost w M) : ∃ v, Desc u v := by
  obtain ⟨x,k,p,g,h,b⟩ := u.bad.further
  exact ⟨⟨x,u.i+k,u.j+k,b⟩,k,p,g,h,rfl,rfl⟩

theorem Desc.trans {u v z : Lost w M} (a : Desc u v) (b : Desc v z) : Desc u z := by
  obtain ⟨k,p,g,h,e,f⟩ := a
  obtain ⟨l,q,r,s,m,n⟩ := b
  exact ⟨k+l,p++q,by cases p <;> simp_all,h.add s,by omega,by omega⟩

open Classical in
noncomputable def cost (u : Lost w M) :=
  if Directed w (leaf u.x) then (M-u.j).toNat else (M+u.i).toNat

theorem Desc.cheaper {u v : Lost w M} (a : Desc u v) (r : u.x = v.x) :
    v.cost < u.cost := by
  obtain ⟨k,p,g,h,e,f⟩ := a
  rw [r] at h
  have o := v.bad.opened
  have hz := h.neZero g
  unfold cost
  rw [r]
  by_cases z : 0 < k
  · have d := h.oriented z g
    have b : v.j ≤ M := Int.le_of_not_gt fun t => o.2 (Cut.self d t)
    rw [ite_eq_left d,ite_eq_left d]
    omega
  · have d := h.flip.oriented (by omega) g
    have b : -v.i ≤ M := Int.le_of_not_gt fun t => o.1 (Cut.self d t)
    have t : ¬ Directed w (leaf v.x) := fun l => l.2 d.1
    rw [ite_eq_right t,ite_eq_right t]
    omega

end Lost

end TLCA12.Offset.SpanTest.Tree
