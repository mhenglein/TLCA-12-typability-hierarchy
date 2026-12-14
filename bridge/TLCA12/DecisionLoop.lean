import TLCA12.DecisionPrice

/-! A negative loop may be repeated for any budget. Otherwise the
empty iteration gives the exact minimum. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}
variable {P Q : Language} {b : Bool} {p q : Price}

theorem repeatTo (e : P i) (h : weight b i ≤ -1) (n : Nat) :
    ∃ k, Star P k ∧ weight b k ≤ -(n : Int) := by
  induction n with
  | zero => exact ⟨0,.nil,by simp [weight]⟩
  | succ n ih =>
    obtain ⟨j,g,w⟩ := ih
    exact ⟨_,.cons e g,by rw [weight.add];omega⟩

theorem Star.nonneg (n : ¬∃ i, P i ∧ weight b i ≤ -1) (h : Star P i) : 0 ≤ weight b i := by
  induction h with
  | nil => rw [weight.zero];exact Int.le_refl _
  | @cons j k e _ ih =>
    have : ¬weight b j ≤ -1 := fun p => n ⟨j,e,p⟩
    rw [weight.add]
    omega

theorem Best.loop (h : Best b P p) : Best b (Star P) p.loop := by
  intro a
  rw [Price.loop_iff,h]
  constructor
  · rintro (⟨i,e,w⟩|v)
    · obtain ⟨k,g,r⟩ := repeatTo e w (-a).toNat
      exact ⟨k,g,by omega⟩
    · exact ⟨0,.nil,by rwa [weight.zero]⟩
  · rintro ⟨i,e,w⟩
    by_cases n : ∃ i, P i ∧ weight b i ≤ -1
    · exact Or.inl n
    · exact Or.inr (Int.le_trans (e.nonneg n) w)

abbrev Table (V : Type) := V → V → Price

def update (D : Table V) (v : V) : Table V :=
  fun x y => (D x y).either (((D x v).plus (D v v).loop).plus (D v y))

def Exact (b : Bool) (R : Matrix V) (D : Table V) :=
  ∀ x y, Best b (R x y) (D x y)

variable {R : Matrix V} {D : Table V}

theorem Exact.update (h : Exact b R D) (v : V) :
    Exact b (Pivot R v) (update D v) := by
  intro x y
  apply ((h x y).either (((h x v).plus (h v v).loop).plus (h v y))).congr
  intro k
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,c,⟨a,d,p,g,rfl⟩,t,rfl⟩
    exact ⟨a,d,c,p,g,t,rfl⟩
  · rintro ⟨a,d,c,p,g,t,rfl⟩
    exact ⟨_,c,⟨a,d,p,g,rfl⟩,t,rfl⟩

def compute (D : Table V) : List V → Table V
  | [] => D
  | v :: xs => update (compute D xs) v

theorem Exact.compute (h : Exact b R D) (xs : List V) :
    Exact b (Elim R xs) (compute D xs) := by
  induction xs with
  | nil => exact h
  | cons v xs ih => exact ih.update v

end TLCA12.Offset.Pattern.Decision
