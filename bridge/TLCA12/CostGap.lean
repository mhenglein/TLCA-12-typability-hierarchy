import TLCA12.CostNumeral

/-!
Across a gap of g+1 orders, every lower-order proof has a payload
or a quantifier path longer than a tower with g+1 exponential levels.
The comparison uses linear reindexing, independent of both orders.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

variable {V W Z : List Kind} {j : Kind} {r H q d n i : Nat} {Γ Δ : OCtx V}
  {A B C : Con V .star} {P : Con W .star} {t f x : Tm} {σ : KSub V Z}
open Tm

theorem uniform {j : Nat} (h : Ranked r [] (witness j) (.arr A A)) :
    ∃ H q, ∀ n, Proof r H q [] (family j n) (.arr A A) := by
  obtain ⟨B,m,p⟩ := adequate.mp h
  let H := max B (height (.arr A A))
  have dom : height (.arr A A) ≤ H := Nat.le_max_right ..
  have act : height A ≤ H := by rw [height] at dom; omega
  have fit := h.fits
  have repTyped (k : Nat) :
      Proof r H m [A,.arr A A] (rep (.var 1) (.var 0) k) A := by
    induction k with
    | zero => exact .var rfl fit.1
    | succ k ih => exact .ap (.var rfl fit) ih act
  exact ⟨H,m,fun n => .ap (.lam (.lam (repTyped (n+2)) fit.1) fit)
    (p.weaken (Nat.le_max_left ..) (Nat.le_refl _)) dom⟩

theorem upper (j : Nat) :
    ∃ (A : Con [] .star) (H q : Nat), ∀ n, Proof (j+1) H q [] (family j n) (.arr A A) :=
  ⟨_,uniform (Positive.witness j)⟩

/-- The comparison is not vacuous. All these terms have first-order proofs. -/
theorem firstOrder (j n : Nat) :
    ∃ (A : Con [.star] .star) (H q : Nat), Proof 1 H q [] (family j n) A := by
  obtain ⟨A,H,q,h⟩ := upper j
  obtain ⟨_,t⟩ := closed_collapse (h n).ranked.omega
  exact ⟨_,adequate.mp (t.toRanked Target.singletonNames)⟩

theorem towerAdd (a b x : Nat) : tower a (tower b x) = tower (a+b) x := by
  induction a with
  | zero => simp
  | succ a ih => rw [tower_succ,ih,Nat.succ_add,tower_succ]

/-- Remove the target's normalization allowance from both sides. -/
theorem rawGap {g : Nat} (p : Proof r H q Γ (family (r+g) n) A) :
    tower (g+1) n < start q H + (n+1)*charge q H := by
  have h := lower p
  rw [Nat.add_assoc,← towerAdd] at h
  apply Nat.lt_of_not_ge
  intro no
  exact Nat.not_succ_le_self _ (Nat.le_trans h (tower_mono r no))

private theorem growth (b : Nat) (qb : q+1 ≤ b) (h : H ≤ b^d) :
    grow q H ≤ b^(d+1) := by
  rw [grow,Nat.pow_succ,Nat.mul_comm (b^d)]
  have h' := Nat.mul_le_mul qb h
  rwa [Nat.succ_mul,Nat.add_comm (q*H)] at h'

private theorem iterGrowth (k b : Nat) (qb : q+1 ≤ b) (h : H ≤ b^d) :
    Nat.repeat (grow q) k H ≤ b^(d+k) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact growth b qb ih

/-- A deliberately loose polynomial keeps the constants independent of r. -/
theorem polynomial {b : Nat} (bh : H ≤ b) (bq : q+q+1 ≤ b) (b2 : 2 ≤ b) :
    start q H + (n+1)*charge q H ≤ (n+2)*b^15 := by
  have a : initial q H ≤ b^5 :=
    iterGrowth (d := 1) 4 b (by omega) (by simpa using bh)
  have s : start q H ≤ b^12 := iterGrowth 7 b bq a
  have g : grow (q+q) (start q H) ≤ b^13 := growth b bq s
  have big {x t : Nat} (h : x ≤ b^t) (e : t ≤ 13) : (q+q)*x ≤ b^14 := by
    rw [Nat.pow_succ b 13,Nat.mul_comm (b^13)]
    exact Nat.mul_le_mul (by omega) (Nat.le_trans h (Nat.pow_le_pow_right (by omega) e))
  have c : charge q H ≤ b^15 := by
    have u := Nat.add_le_add (big a (by decide)) (big g (by decide))
    apply Nat.le_trans u
    rw [← Nat.two_mul,Nat.pow_succ b 14,Nat.mul_comm (b^14)]
    exact Nat.mul_le_mul_right _ b2
  rw [Nat.succ_mul (n+1),Nat.add_comm ((n+1)*_)]
  exact Nat.add_le_add (Nat.le_trans s (Nat.pow_le_pow_right (by omega) (by decide)))
    (Nat.mul_le_mul_left _ c)

def scale (m : Nat) := 64*(m+1)

private theorem scale_tower (g m : Nat) :
    scale (tower g m) ≤ tower g (scale m) := by
  induction g with
  | zero => exact Nat.le_refl _
  | succ g ih =>
    rw [tower_succ,tower_succ]
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) ih)
    have hl : 1 ≤ 2^tower g m := Nat.pow_pos (by decide)
    calc
      scale (2^tower g m) ≤ 2^(7+tower g m) := by
        rw [Nat.pow_add]
        unfold scale
        omega
      _ ≤ 2^scale (tower g m) := Nat.pow_le_pow_right (by decide) (by unfold scale; omega)

private theorem bottom_le (g m : Nat) : m ≤ tower g m := by
  induction g with
  | zero => exact Nat.le_refl _
  | succ g ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

/-- One exponential level per missing constructor order, simultaneously
for all input lengths after the fixed affine change of variable. -/
theorem separation {g m : Nat} (p : Proof r H q Γ (family (r+g) (scale m)) A) :
    tower (g+1) m < max H q := by
  have low := rawGap p
  rw [tower_succ] at low ⊢
  apply Nat.lt_of_not_ge
  intro no
  let z := tower g m
  let b := 2^(z+2)
  have mz : m ≤ z := bottom_le g m
  have zx : z < 2^z := Nat.lt_two_pow_self
  have be : b = 2^z * 4 := Nat.pow_add 2 z 2
  change max H q ≤ 2^z at no
  have poly := polynomial (H := H) (q := q) (n := scale m) (b := b)
    (by omega) (by omega) (by omega)
  have coeff : scale m + 2 ≤ 2^(7+z) := by
    rw [Nat.pow_add]
    unfold scale
    omega
  apply Nat.not_lt_of_ge _ low
  apply Nat.le_trans poly
  apply Nat.le_trans (Nat.mul_le_mul_right _ coeff)
  unfold b
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans _ (scale_tower g m)
  change 7 + z + (z+2)*15 ≤ scale z
  unfold scale
  omega

end TLCA12.Cost
