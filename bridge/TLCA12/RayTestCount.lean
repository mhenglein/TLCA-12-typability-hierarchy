import TLCA12.CrossTestBoundary

/-! In a feasible extension the count of each letter left over after
the sending word is bounded by truncated subtraction. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable [DecidableEq X]

theorem counts (x : X) (h : Same D s t) : s.count x = t.count x := by
  induction h with
  | refl => rfl
  | cons _ ih => simp only [List.count_cons,ih]
  | swap =>
    simp only [List.count_cons]
    omega
  | trans _ _ a b => exact a.trans b

theorem leCount (x : X) (h : Divides D s t) : s.count x ≤ t.count x := by
  obtain ⟨a,g⟩ := h
  rw [counts x g,List.count_append]
  exact Nat.le_add_right _ _

theorem residual (form : ends D G p = Divides D s) (ok : ends D G (e::p) t) :
    ∃ y, ends D G (e::p) (G.take e ++ y) ∧
          ∀ x, y.count x = s.count x - (G.give e).count x := by
  obtain ⟨m,h,w,k,_⟩ := WalkTest.extend.mp ok
  rw [form] at h
  obtain ⟨z,g⟩ := h
  obtain ⟨b,a,y,l,r,apart⟩ := factor (Return.overlap (k.symm.trans g))
  have ext : Same D (G.give e ++ y) (s ++ a) := by
    apply (l.post y).trans
    apply Same.trans _ (r.post a).symm
    simpa only [List.append_assoc] using (exchange apart).pre b
  refine ⟨y,WalkTest.extend.mpr ⟨G.give e ++ y,?_,y,.refl _,.refl _⟩,?_⟩
  · rw [form]
    exact ⟨a,ext⟩
  · intro x
    rw [counts x l,counts x r,List.count_append,List.count_append]
    by_cases m : x ∈ a
    · have no : x ∉ y := fun j => apart x m x j (D.same x)
      rw [List.count_eq_zero_of_not_mem no]
      omega
    · rw [List.count_eq_zero_of_not_mem m]
      omega

end TLCA12.Offset.RayTest
