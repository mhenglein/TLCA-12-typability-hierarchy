import TLCA12.DecisionOneStep
import TLCA12.PatternSigns

/-! The diagonal questions use the two thresholds at zero.
No residue class information is required here. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

def Price.present : Price → Bool
  | .empty => false
  | _ => true

def Price.low : Price → Bool
  | .empty => false
  | .fixed i => decide (i ≤ 0)
  | .unbounded => true

theorem Best.present {s : Bool} {P : Language} {p : Price} (h : Best s P p) :
    p.present = true ↔ ∃ i, P i := by
  constructor
  · intro m
    have a : ∃ a, p.allows a := by
      cases p with
      | empty => cases m
      | fixed i => exact ⟨i,Int.le_refl _⟩
      | unbounded => exact ⟨0,trivial⟩
    obtain ⟨k,g⟩ := a
    obtain ⟨i,d,_⟩ := (h k).mp g
    exact ⟨i,d⟩
  · rintro ⟨i,e⟩
    have := (h _).mpr ⟨_,e,Int.le_refl _⟩
    cases p <;> simp_all [Price.present,Price.allows]

theorem Best.low {s : Bool} {P : Language} {p : Price} (h : Best s P p) :
    p.low = true ↔ ∃ i, P i ∧ weight s i ≤ 0 := by
  rw [← h 0]
  cases p <;> simp [Price.low,Price.allows]

variable {G : Graph V}

def Minus (G : Graph V) (x : V) := ∃ i, G.Down x i x ∧ i ≤ 0
def Plus (G : Graph V) (x : V) := ∃ i, G.Down x i x ∧ 0 ≤ i

theorem safe_iff : G.Safe ↔ ∀ x, ¬(Minus G x ∧ Plus G x) := by
  constructor
  · rintro h x ⟨⟨i,a,e⟩,⟨j,b,f⟩⟩
    have z : j ≠ 0 := fun w => h x (w ▸ b)
    have := h.sameSign b a (by omega)
    omega
  · intro h x e
    exact h x ⟨⟨_,e,Int.le_refl _⟩,⟨_,e,Int.le_refl _⟩⟩

theorem aligned_iff (s : G.Safe) :
    G.Aligned ↔ ∀ x y, (∃ j, G.Down x j y) →
      ¬ ((Minus G x ∧ Plus G y) ∨ (Plus G x ∧ Minus G y)) := by
  constructor
  · rintro a x y ⟨j,h⟩ (⟨⟨i,f,l⟩,⟨k,g,r⟩⟩|⟨⟨i,f,l⟩,⟨k,g,r⟩⟩)
    all_goals
      have z : i ≠ 0 := fun w => s x (w ▸ f)
      have t : k ≠ 0 := fun w => s y (w ▸ g)
      have := a f h g
      omega
  · intro a x y i j k f h g
    have e := a x y ⟨_,h⟩
    constructor
    · intro p
      exact Int.lt_of_not_ge (fun r => e (.inr ⟨⟨_,f,by omega⟩,⟨_,g,r⟩⟩))
    · intro p
      exact Int.lt_of_not_ge (fun r => e (.inl ⟨⟨_,f,r⟩,⟨_,g,by omega⟩⟩))

end TLCA12.Offset.Pattern.Decision
