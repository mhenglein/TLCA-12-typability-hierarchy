import TLCA12.CyclicCriterion
import TLCA12.WalkTestLive

/-! A nonempty intersection of principal trace right ideals is
principal, even over an infinite family. Among common prefixes of all
members take one of greatest length. A join shows that it is greatest. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Adapter
variable {a b c : List X}

theorem extendDivides (h : Divides D a b) (g : Divides D b c) : Divides D a c := by
  obtain ⟨w,e⟩ := h
  obtain ⟨z,f⟩ := g
  exact ⟨w ++ z,by rw [← List.append_assoc]; exact f.trans (e.post _)⟩

theorem size (h : Divides D a b) : a.length ≤ b.length := by
  obtain ⟨w,e⟩ := h
  rw [LongPath.same_length e,List.length_append]
  exact Nat.le_add_right _ _

variable [DecidableEq X]

theorem greatest {P : List X → Prop} (mem : P t) :
    ∃ w, (∀ z, P z → Divides D w z) ∧
      ∀ u, (∀ z, P z → Divides D u z) → Divides D u w := by
  let good (w : List X) := ∀ z, P z → Divides D w z
  have ex : ∃ w, good w := ⟨[],fun z _ => ⟨z,.refl _⟩⟩
  obtain ⟨w,low,best⟩ := Cyclic.leastPair ex (fun u => t.length - u.length) (fun _ => 0)
  refine ⟨w,low,?_⟩
  intro u h
  obtain ⟨x,wx⟩ := low t mem
  obtain ⟨y,uy⟩ := h t mem
  obtain ⟨a,b,eq,join⟩ := Return.join (overlap (wx.symm.trans uy))
  have more : good (w ++ a) := by
    intro z hz
    obtain ⟨s,ws⟩ := low z hz
    obtain ⟨r,ur⟩ := h z hz
    obtain ⟨q,e,_⟩ := join _ _ (ws.symm.trans ur)
    exact ⟨q,by rw [List.append_assoc]; exact ws.trans (e.pre _)⟩
  have small := size (more t mem)
  have ge := best _ more
  cases a with
  | nil => exact ⟨b,by simpa using eq⟩
  | cons g a =>
    exfalso
    apply ge
    left
    simp only [List.length_append,List.length_cons] at small ⊢
    omega

theorem extendEnd (h : ends D G p s) (le : Divides D s t) : ends D G p t := by
  obtain ⟨a,form⟩ := principal ⟨_,h⟩
  rw [form] at h ⊢
  exact extendDivides h le

end TLCA12.Offset.WalkTest
