import TLCA12.DecisionTag

/-! Every recorded shift is genuine. A multiple entry supplies a
witness different from any single proposed value. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}
namespace Tag

def Sound (P : Language) : Tag → Prop
  | .absent => True
  | .single i => P i
  | .many => ∀ z, ∃ i, P i ∧ i ≠ z

variable {p q : Tag} {P Q R : Language}

theorem Sound.le (h : Sound P p) (f : ∀ k, P k → Q k) : Sound Q p := by
  cases p with
  | absent => trivial
  | single i => exact f _ h
  | many =>
    intro z
    obtain ⟨i,e,n⟩ := h z
    exact ⟨i,f _ e,n⟩

theorem Sound.merge (h : Sound P p) (g : Sound P q) : Sound P (p.merge q) := by
  cases p <;> cases q <;> simp only [Tag.merge] <;> try assumption
  rename_i a b
  by_cases e : a = b
  · rw [ite_eq_left e];exact h
  rw [ite_eq_right e]
  intro z
  by_cases k : a = z
  · exact ⟨b,g,by omega⟩
  · exact ⟨a,h,k⟩

theorem Sound.neg (h : Sound P p) (f : ∀ i, P i → Q (-i)) : Sound Q p.neg := by
  cases p with
  | absent => trivial
  | single i => exact f _ h
  | many =>
    intro z
    obtain ⟨i,e,n⟩ := h (-z)
    exact ⟨_,f _ e,by omega⟩

theorem Sound.plus (h : Sound P p) (g : Sound Q q)
    (f : ∀ i j, P i → Q j → R (i+j)) : Sound R (p.plus q) := by
  cases p <;> cases q <;> try trivial
  · exact f _ _ h g
  · rename_i i
    intro z
    obtain ⟨j,e,n⟩ := g (z-i)
    exact ⟨_,f _ _ h e,by omega⟩
  · rename_i j
    intro z
    obtain ⟨i,e,n⟩ := h (z-j)
    exact ⟨_,f _ _ e g,by omega⟩
  · intro z
    obtain ⟨i,e,_⟩ := h 0
    obtain ⟨j,d,n⟩ := g (z-i)
    exact ⟨_,f _ _ e d,by omega⟩

theorem Sound.collect {f : V → Tag} {xs : List V}
    (h : ∀ v ∈ xs, Sound P (f v)) : Sound P (collect xs f) := by
  induction xs with
  | nil => trivial
  | cons v xs ih =>
    exact (h v List.mem_cons_self).merge
      (ih fun w e => h w (List.mem_cons_of_mem v e))

end Tag
end TLCA12.Offset.Pattern.Decision
