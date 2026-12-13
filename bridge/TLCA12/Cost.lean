import TLCA12.CostWritten

/-!
One fixed family at source order r+g+1 costs a tower of g+1
exponentials at order r. The high-order proof has an exact quadratic
size formula for full sequents. The target is nonempty whenever r ≥ 1.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

variable {V W Z : List Kind} {j : Kind} {r H q d n i : Nat} {Γ Δ : OCtx V}
  {A B C : Con V .star} {P : Con W .star} {t f x : Tm} {σ : KSub V Z}
open Tm

private def calls (k : Nat) := rep (.var 1) (.var 0) k

private theorem callSize (k : Nat) : (calls k).nodes = 2*k + 1 := by
  unfold calls
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,nodes,nodes,ih]; omega

private theorem tally (a : A.Fits r) (k : Nat) :
    let E := A.arr A
    let G := [A,E]
    let X := line G (.var 0) A
    let Y := line G (.var 1) E
    Written r G (calls k) A (k*k + k*(X+Y+1) + X) := by
  intro E G X Y
  induction k with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add]
    exact .var rfl a
  | succ k ih =>
    have f : Written r G (.var 1) E Y := .var rfl ⟨a,a⟩
    have eq : line G (.ap (.var 1) (calls k)) A = X + (2*k + 2) := by
      unfold X line
      simp only [nodes,callSize]
      omega
    have p := Written.ap f ih
    rw [eq] at p
    have count : (k+1)*(k+1) + (k+1)*(X+Y+1) + X =
        Y + (k*k+k*(X+Y+1)+X) + (X+(2*k+2)) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    rw [count]
    exact p

/-- Copy the fixed witness proof just once. The numeral's applications
contribute lines of successive lengths X+2, X+4, ..., X+2k. -/
theorem writtenIteration {j : Nat} (h : Ranked r [] (witness j) (.arr A A)) :
    ∃ c d, ∀ k, Written r [] (.ap (num k) (witness j)) (.arr A A) (k*k+c*k+d) := by
  obtain ⟨w,hw⟩ := writable.mp h
  let E := A.arr A
  let G := [A,E]
  let X := line G (.var 0) A
  let Y := line G (.var 1) E
  let L := line [E] (.lam (calls 0)) E
  let N := line [] (num 0) (E.arr E)
  let R := line [] (.ap (num 0) (witness j)) E
  refine ⟨X+Y+7,X+L+N+w+R,?_⟩
  intro k
  have inner : line [E] (.lam (calls k)) E = L + 2*k := by
    unfold L line
    simp only [nodes,callSize]
    omega
  have outer : line [] (num k) (E.arr E) = N + 2*k := by
    unfold N line
    rw [num_size,num_size]
    omega
  have last : line [] (.ap (num k) (witness j)) E = R + 2*k := by
    unfold R line
    rw [nodes,nodes,num_size,num_size]
    omega
  have b : Written r G (calls k) A (k*k+k*(X+Y+1)+X) := tally h.fits.1 k
  have u : Written r [E] (.lam (calls k)) E
      (k*k+k*(X+Y+1)+X + line [E] (.lam (calls k)) E) := .lam b h.fits.1
  rw [inner] at u
  have v : Written r [] (num k) (E.arr E)
      (k*k+k*(X+Y+1)+X+(L+2*k) + line [] (num k) (E.arr E)) := .lam u h.fits
  rw [outer] at v
  have root := Written.ap v hw
  rw [last] at root
  have count : k*k + (X+Y+7)*k + (X+L+N+w+R) =
      k*k+k*(X+Y+1)+X+(L+2*k)+(N+2*k)+w+(R+2*k) := by
    rw [Nat.mul_comm (X+Y+7)]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  rw [count]
  exact root

theorem writtenUpper (j : Nat) :
    ∃ (A : Con [] .star) (c d : Nat), ∀ n,
      Written (j+1) [] (family j n) (.arr A A) ((n+2)*(n+2)+c*(n+2)+d) := by
  obtain ⟨c,d,h⟩ := writtenIteration (Positive.witness j)
  exact ⟨_,c,d,fun n => h (n+2)⟩

/-- The order drop is g+1. The source constants and type are fixed
before choosing m. All target result types and contexts are allowed. -/
theorem hierarchy (r g : Nat) (hr : 1 ≤ r) :
    ∃ (A : Con [] .star) (c d : Nat), ∀ m,
      let k := scale m + 2
      let M := family (r+g) (scale m)
      Written (r+g+1) [] M (.arr A A) (k*k+c*k+d) ∧
      (∃ (B : Con [.star] .star) (n : Nat), Written r [] M B n) ∧
      ∀ {V : List Kind} {Γ : OCtx V} {B n}, Written r Γ M B n → tower (g+1) m < n := by
  obtain ⟨A,c,d,h⟩ := writtenUpper (r+g)
  refine ⟨A,c,d,?_⟩
  intro m
  obtain ⟨B,_,_,p⟩ := firstOrder (r+g) (scale m)
  exact ⟨h (scale m),⟨B,writable.mp (p.ranked.mono hr)⟩,fun t => writtenLower t⟩

theorem adjacent (r m : Nat) (p : Written r Γ (family r (scale m)) A n) :
    2^m < n := writtenLower (g := 0) p

end TLCA12.Cost
